import V1.Controls.E19

namespace V1.Controls.BZ1
open V1 V1.Chain V1.Controls
open V1.Controls.E19

/-! ## Core -/

def bookZeroReadSet (inp : CoreIn) : IO (Except Finding (Std.HashMap String String)) := do
  let h ← match ← manifestHeath inp with | .error f => return .error f | .ok h => pure h
  let rel := "reads/bookzero/GATE.md"
  let _ ← match ← readEvidence inp rel with | .error f => return .error f | .ok s => pure s
  let rubric ← match ← resolveGateRubric inp.tree (some (inp.evidence?.get! / rel)) true with
    | .error e => return .error (inputMalformed ("evidence/" ++ rel) e) | .ok h => pure h
  match ← sharedLeanReadSet inp.tree inp.units h rubric with
  | .error e => return .error (inputMalformed "units/units.json" e)
  | .ok m =>
    for (key, sha) in m do
      if !isHexLower64 sha then
        if key.startsWith "file:" then
          return .error (inputMissing (String.ofList (key.toList.drop 5)) "required audit source missing")
        if key.startsWith "heath:" then return .error (inputMissing "--heath" s!"required source page {key} is not bound")
        return .error (inputMalformed ("evidence/" ++ rel) "rubric body missing")
    return .ok m

def rootsFindings (inp : CoreIn) : IO (Array Finding) := do
  let text ← match ← inp.readDeclared "units/units.json" with | .error f => return #[f] | .ok s => pure s
  let graph ← match Verify.JValue.parse text >>= Verify.Graph.parse with
    | .error e => return #[inputMalformed "units/units.json" e] | .ok g => pure g
  let rows := graph.units.filter (fun u => #["core", "figure", "figure-diagonals"].contains u.short)
  if rows.size != 3 || #["core", "figure", "figure-diagonals"].any (fun n => (rows.filter (·.short == n)).size != 1) ||
      rows.any (fun u => u.kind != "foundations" || u.owns.isEmpty) then return #[finding "bookzero_roots"]
  -- Check the literal prefix of each charter pattern as well as its actual expansion.
  -- A named absent outside file is still outside the roots.
  let doc ← match parseJsonStr text with | .error e => return #[inputMalformed "units/units.json" e] | .ok v => pure v
  for row in (valField? doc "units" >>= valList?).getD #[] do
    if !#["core", "figure", "figure-diagonals"].contains ((valFieldStr? row "short").getD "") then continue
    let some ps := valField? row "charter" >>= fun c => valField? c "owns" >>= valList?
      | return #[finding "bookzero_roots"]
    for p in ps do
      let some s := valStr? p | return #[finding "bookzero_roots"]
      let s := if s.startsWith "!" then String.ofList (s.toList.drop 1) else s
      if !canonicalRel s || !bookZeroRoots.any (fun root => s.startsWith root) then return #[finding "bookzero_roots"]
  let elements ← walkRegularFiles (inp.tree / "Elements") [] []
  for path in (elements.map ("Elements/" ++ ·)).filter isBookZero do
    if (rows.filter (fun u => u.claims path)).size != 1 || (graph.units.filter (fun u => u.claims path)).size != 1 then return #[finding "bookzero_roots"]
  return #[]

/-- Parse the planted-fault table independently of the read-set binding. -/
def parsePlanted (txt : String) (readSet? : Option (Std.HashMap String String) := none) :
    Except Finding (Array PlantedFault) := do
  let rel := "reads/bookzero/PLANTED.tsv"
  let rows ← match tsv ("evidence/" ++ rel) txt #["id", "path", "sha256_planted", "sha256_true", "veto", "lines"] with
    | .error f => throw f | .ok rs => pure rs
  let mut out : Array PlantedFault := #[]
  for row in rows do
    let id := row[0]!
    let bad := finding "canary_unbound" [if (anchorForm? id).isSome then id else hashAnchor id]
    if !A76.canonicalId id || !canonicalRel row[1]! || !isHexLower64 row[2]! || !isHexLower64 row[3]! ||
        row[2]! == row[3]! || readSet?.any (fun rs => rs["file:" ++ row[1]!]? != some row[3]!) ||
        !#["A", "B", "C", "D", "E"].contains row[4]! || out.any (fun p => p.id == id || p.path == row[1]!) then throw bad
    let mut lines : Array (Nat × Nat) := #[]
    for item in row[5]!.splitOn "," do
      let pair ← match item.splitOn "-" with
        | [n] => match n.toNat? with | some a => pure (a,a) | none => throw bad
        | [a,b] => match a.toNat?, b.toNat? with | some a, some b => pure (a,b) | _,_ => throw bad
        | _ => throw bad
      if pair.1 == 0 || pair.2 < pair.1 || lines.any (fun (a,b) => pair.1 <= b && a <= pair.2) then throw bad
      lines := lines.push pair
    if lines.isEmpty then throw bad
    out := out.push { id, path := row[1]!, plantedSha := row[2]!, trueSha := row[3]!, veto := row[4]!, lines }
  return out

def loadPlanted (inp : CoreIn) (readSet : Std.HashMap String String) : IO (Except Finding (Array PlantedFault)) := do
  let rel := "reads/bookzero/PLANTED.tsv"
  let txt ← match ← readEvidence inp rel with | .error f => return .error f | .ok s => pure s
  return parsePlanted txt (some readSet)

def findingMatches (fault : PlantedFault) (item : Base.Value) : Bool := Id.run do
  if valFieldStr? item "veto" != some fault.veto then return false
  let some loc := valFieldStr? item "at" | return false
  let [path, line] := loc.splitOn ":" | return false
  let some n := line.toNat? | return false
  return path == fault.path && fault.lines.any (fun (a,b) => a <= n && n <= b)

/-! ## R840.2: one warm check of a missed plant (job bzconfirm, 3 Dec 2026)

The owner's ruling R840.2 (3 Dec 2026): a reader whose answer misses a planted fault is shown the place and has one
check to confirm it, with no second cold read. A family's audit is its first answer and, at most, one confirm answer
by the same reader: shown its own answer and the place of each plant the first answer did not list, asked what it
makes of it. The confirm counts a plant as
found only by a veto of the plant's kind at the plant's place; nothing else is taken from it; a confirm veto that is
no plant, a place that is no plant's or names a plant the first answer listed, refuse it. With no confirm, nothing
here changes anything. -/

/-- The plant a place (`path:line`) names: the one whose path it is and whose lines hold the line. -/
def placeFault? (faults : Array PlantedFault) (place : String) : Option PlantedFault := Id.run do
  let [path, line] := place.splitOn ":" | return none
  let some n := line.toNat? | return none
  return faults.find? (fun f => f.path == path && f.lines.any (fun (a,b) => a <= n && n <= b))

/-- One family's plants: found in the first answer (`cold`), missed there and confirmed in the one warm check
    (`warm`), neither (`missed`); `refused` says why a confirm counts for nothing (empty: none, or lawful). -/
structure Tally where
  cold : Array String := #[]
  warm : Array String := #[]
  missed : Array String := #[]
  refused : Array String := #[]
  deriving Inhabited, BEq, Repr

def vetoItems (gate : Base.Value) : Array Base.Value :=
  (valField? gate "findings" >>= fun f => valField? f "veto" >>= valList?).getD #[]

/-- R840.2's rule on the two parsed blocks; `confirm?` is the confirm block and the places it asked. -/
def confirmTally (faults : Array PlantedFault) (first : Base.Value)
    (confirm? : Option (Base.Value × Array String) := none) : Tally := Id.run do
  let items := vetoItems first
  let coldIds := (faults.filter (fun f => items.any (findingMatches f))).map (·.id)
  let rest := faults.filter (fun f => !coldIds.contains f.id)
  let some (gate, places) := confirm? | return { cold := coldIds, missed := rest.map (·.id) }
  let mut refused : Array String := #[]
  let mut asked : Array String := #[]
  if places.isEmpty then refused := refused.push "no place asked"
  for place in places do
    match placeFault? faults place with
    | none => refused := refused.push s!"{place} is no plant's place"
    | some f =>
      if coldIds.contains f.id then refused := refused.push s!"{place}: the first answer listed that plant"
      else if asked.contains f.id then refused := refused.push s!"{place}: a second place of one plant"
      else asked := asked.push f.id
  if valFieldStr? gate "unit" != some "bookzero" || valField? gate "complete" != some (.bool true) ||
      (valField? gate "findings" >>= fun f => valField? f "veto" >>= valList?).isNone then
    refused := refused.push "the confirm block is not a complete bookzero block"
  let confirmItems := vetoItems gate
  for item in confirmItems do
    if !faults.any (fun f => findingMatches f item) then
      refused := refused.push s!"the confirm gave a veto that is no plant ({(valFieldStr? item "at").getD "no place"})"
  if !refused.isEmpty then return { cold := coldIds, missed := rest.map (·.id), refused }
  let warmIds := (rest.filter (fun f => asked.contains f.id && confirmItems.any (findingMatches f))).map (·.id)
  return { cold := coldIds, warm := warmIds, missed := (rest.filter (fun f => !warmIds.contains f.id)).map (·.id) }

/-- The words the record prints for one family (and the release notes may quote). -/
def Tally.text (family : String) (t : Tally) : String :=
  let names := fun (xs : Array String) => if xs.isEmpty then "" else s!" ({String.intercalate ", " xs.toList})"
  s!"{family}: found cold: {t.cold.size}{names t.cold}; missed cold and confirmed in one warm check: {t.warm.size}{names t.warm}" ++
    (if t.missed.isEmpty then "" else s!"; not found: {t.missed.size}{names t.missed}") ++
    (if t.refused.isEmpty then "" else s!"; confirm refused: {String.intercalate "; " t.refused.toList}")

def confirmRel : String := "reads/bookzero/CONFIRM.tsv"

def confirmHeader : Array String := #["family", "job", "model", "started_at", "completed_at", "first_answer_sha256",
  "answer_path", "answer_sha256", "prompt_path", "prompt_sha256", "places"]

structure ConfirmRow where
  family : String
  job : String
  model : String
  startedAt : String
  completedAt : String
  firstAnswerSha : String
  answerPath : String
  answerSha : String
  promptPath : String
  promptSha : String
  places : Array String
  deriving Inhabited

/-- `CONFIRM.tsv`: at most one row per family (a second confirm is refused), places `path:line` joined by commas. -/
def parseConfirmRows (anchor txt : String) : Except Finding (Array ConfirmRow) := do
  let rows ← tsv anchor txt confirmHeader true
  let mut out : Array ConfirmRow := #[]
  for r in rows do
    let places := (r[10]!.splitOn ",").toArray
    let jobOk := !r[1]!.isEmpty && r[1]!.toList.all (fun c => c.isAlphanum || c == '.' || c == '_' || c == '-')
    let modelOk := !r[2]!.isEmpty && r[2]!.toList.all (fun c => c.isAlphanum || c == '.' || c == '_' || c == '-')
    let timesOk := match parseRfc3339 r[3]!, parseRfc3339 r[4]! with
      | some s, some e => s.le e
      | _, _ => false
    if !#["claude", "astra"].contains r[0]! || out.any (·.family == r[0]!) || !jobOk || !modelOk || !timesOk ||
        !isHexLower64 r[5]! || !isHexLower64 r[7]! || !isHexLower64 r[9]! ||
        !canonicalRel r[6]! || !canonicalRel r[8]! || !r[6]!.startsWith "reads/bookzero/" ||
        !r[8]!.startsWith "reads/bookzero/" ||
        places.any (fun pl => match pl.splitOn ":" with
          | [path, line] => !canonicalRel path || line.toNat?.isNone
          | _ => true) then
      throw (inputMalformed anchor "an invalid confirm row, or a second confirm of one family (R840.2: at most one)")
    let row : ConfirmRow := {
      family := r[0]!
      job := r[1]!
      model := r[2]!
      startedAt := r[3]!
      completedAt := r[4]!
      firstAnswerSha := r[5]!
      answerPath := r[6]!
      answerSha := r[7]!
      promptPath := r[8]!
      promptSha := r[9]!
      places := places }
    out := out.push row
  return out

private def isPlaceLeftBad (c : Char) : Bool :=
  c.isAlphanum || c == '/' || c == '_' || c == '-' || c == '.' || c == ':'

private def isPlaceRightBad (c : Char) : Bool :=
  c.isAlphanum || c == '/' || c == '_' || c == ':' || c == '-'

/-- `pl` (`path:line`) occurs in `prompt` as a whole place token, not as a substring of another path or line number. -/
def promptContainsPlace (prompt pl : String) : Bool := Id.run do
  let parts := (prompt.splitOn pl).toArray
  if parts.size < 2 then return false
  for i in [0 : parts.size - 1] do
    let left := parts[i]!
    let right := parts[i + 1]!
    let leftOk := if left.isEmpty then i == 0 else !(left.toList.getLast?.any isPlaceLeftBad)
    let rightOk := if right.isEmpty then i + 1 == parts.size - 1 else !(right.toList.head?.any isPlaceRightBad)
    if leftOk && rightOk then return true
  return false

/-- The family's confirm, bound to its first read: the same model, another job, after the first read and before
    `--at`, the first answer's digest, the confirm answer's and prompt's digests (the answer neither the prompt, nor
    the family's first answer, nor the other family's confirm answer; core also refuses the other family's first
    answer), the stored block equal to the answer's last gate block (both digests computed), a gate that names no
    other family, and every place asked written in the prompt as a whole place (promptContainsPlace's boundaries).
    `none` when the family has none. -/
def loadConfirm (inp : CoreIn) (family : String) (p : ReadPacket) (rows : Array ConfirmRow) :
    IO (Except Finding (Option (Base.Value × Array String))) := do
  let some c := rows.find? (·.family == family) | return .ok none
  let bad := finding "unbound_answer" [family]
  if some c.model != valFieldStr? p.binding "model" || (valFieldStr? p.binding "job").isNone ||
      some c.job == valFieldStr? p.binding "job" || c.firstAnswerSha != p.answerSha ||
      c.answerPath == c.promptPath || c.answerSha == c.promptSha || c.answerSha == p.answerSha ||
      rows.any (fun d => d.family != family && d.answerSha == c.answerSha) then
    return .error bad
  let some started := parseRfc3339 c.startedAt | return .error bad
  let some ended := parseRfc3339 c.completedAt | return .error bad
  if !p.completed.le started || !started.le ended || !(inp.at?.bind parseRfc3339).any (ended.le ·) then return .error bad
  let raw ← match ← readEvidence inp c.answerPath with | .error f => return .error f | .ok s => pure s
  if Base.Sha256.digest raw.toUTF8 != c.answerSha then return .error bad
  let gate ← match gateFromAnswer raw with
    | .error e => return .error (inputMalformed ("evidence/" ++ c.answerPath) e) | .ok v => pure v
  if (valFieldStr? gate "family").any (· != family) then return .error bad
  let storedRel := s!"reads/bookzero/gates/{family}.confirm.json"
  let stored ← match ← readEvidence inp storedRel with | .error f => return .error f | .ok s => pure s
  let storedGate ← match strictJson stored with
    | .error e => return .error (inputMalformed ("evidence/" ++ storedRel) e) | .ok v => pure v
  match cjDigest storedGate, cjDigest gate with
  | .ok a, .ok b => if a != b then return .error bad
  | _, _ => return .error bad
  let prompt ← match ← readEvidence inp c.promptPath with | .error f => return .error f | .ok s => pure s
  if Base.Sha256.digest prompt.toUTF8 != c.promptSha || c.places.any (fun pl => !promptContainsPlace prompt pl) then
    return .error bad
  return .ok (some (gate, c.places))

/-- The parsed gate is E19's authenticated snapshot. A planted finding does not
    obey a reader's NOT CLEAR verdict, and a score never determines the audit. -/
def auditGateFindings (inp : CoreIn) (family : String) (p : ReadPacket)
    (faults : Array PlantedFault) (auth : AuthorityTable)
    (confirm? : Option (Base.Value × Array String) := none) : IO (Array Finding) := do
  let mut fs : Array Finding := #[]
  let bad := finding "not_clear" [family]
  let gate := p.gate
  if valFieldStr? gate "unit" != some "bookzero" || valField? gate "complete" != some (.bool true) ||
      !(#["CLEAR", "NOT CLEAR"].contains ((valFieldStr? gate "verdict").getD "")) then fs := fs.push bad
  let vets := (valField? gate "vetoes" >>= valDict?).getD #[]
  if vets.size != 5 || #["A", "B", "C", "D", "E"].any (fun k => !(vets.any (·.1 == k))) then fs := fs.push bad
  let items := (valField? gate "findings" >>= fun f => valField? f "veto" >>= valList?).getD #[]
  let mut ids : Array String := #[]
  for item in items do
    let id := (valFieldStr? item "id").getD ""
    let veto := (valFieldStr? item "veto").getD ""
    if id.isEmpty || ids.contains id || !faults.any (fun fault => findingMatches fault item) ||
        !(vets.find? (·.1 == veto)).any (fun v => valField? v.2 "fires" == some (.bool true)) then fs := fs.push bad
    ids := ids.push id
  for (v, detail) in vets do
    if valField? detail "tested" != some (.bool true) then fs := fs.push bad
    match valField? detail "fires" with
    | some (.bool false) => pure ()
    | some (.bool true) =>
      if (trimStr ((valFieldStr? detail "evidence").getD "")).isEmpty ||
          !(items.any (fun item => valFieldStr? item "veto" == some v)) then fs := fs.push bad
    | _ => fs := fs.push bad
  let tally := confirmTally faults gate confirm?
  for fault in faults do
    if !items.any (findingMatches fault) && !tally.warm.contains fault.id then fs := fs.push (finding "canary_missed" [family])
  if !tally.refused.isEmpty then fs := fs.push bad
  let some supplies := valField? gate "supply" >>= valList? | return fs.push bad
  if !supplies.isEmpty then fs := fs.push bad
  let scope := p.readSet.toArray.foldl (fun set (key,_) =>
    if key.startsWith "file:" then set.insert (String.ofList (key.toList.drop 5)) else set) ({} : Std.HashSet String)
  let (_, settlementFs) ← acceptedSettlements inp "bookzero" family p auth (some scope)
  return fs ++ settlementFs

def core (inp : CoreIn) : IO CoreOut := do
  let auth ← match ← inp.authority with | .error f => return CoreOut.ofFindings #[f] | .ok a => pure a
  let mut fs ← rootsFindings inp
  let current ← match ← bookZeroReadSet inp with | .error f => return CoreOut.ofFindings (fs.push f) | .ok m => pure m
  let mut snapshots : Std.HashMap String String := {}
  let mut setSha := ""
  -- R840.2: the confirms, if any; an absent CONFIRM.tsv changes nothing.
  let mut confirms : Array ConfirmRow := #[]
  match ← readEvidence inp confirmRel with
  | .error f => if keyCause f.key != "input_missing" then fs := fs.push f
  | .ok txt =>
    match parseConfirmRows ("evidence/" ++ confirmRel) txt with
    | .error f => fs := fs.push f
    | .ok rows => confirms := rows
  for family in #["claude", "astra"] do
    let packet ← match ← loadPacket inp .bookZero family with | .error f => fs := fs.push f; continue | .ok p => pure p
    snapshots := snapshots.insert family packet.answerSha
    setSha := packet.digest
    for (key,sha) in packet.readSet do
      if !current.contains key || !isHexLower64 sha then
        let path := if key.startsWith "file:" then String.ofList (key.toList.drop 5) else key
        fs := fs.push (finding "unbound_element" [if canonicalRel path then treePathAnchor path else hashAnchor path])
    fs := fs ++ manifestFindings "bookzero" packet.readSet current #[]
    for (key,_) in current do
      if !packet.readSet.contains key then
        let path := if key.startsWith "file:" then String.ofList (key.toList.drop 5) else key
        fs := fs.push (finding "unbound_element" [if canonicalRel path then treePathAnchor path else hashAnchor path])
    -- Preserve the specified void key and give the frozen compared-input harness
    -- the content discriminator it additionally requires for this declared raw input.
    if packet.readSet["file:AXIOMS.md"]? != current["file:AXIOMS.md"]? then
      fs := fs.push (finding "void" ["file", "AXIOMS.md", "head"])
    let planted ← match ← loadPlanted inp packet.readSet with | .error f => fs := fs.push f; continue | .ok ps => pure ps
    -- A canary binds the exact handed bytes even if the manifest itself was re-pinned.
    for fault in planted do
      let actual ← A76.readBytes inp.evidence?.get! (packet.repo ++ "/" ++ fault.path) ("evidence/" ++ packet.repo ++ "/" ++ fault.path)
      if actual.toOption.map Base.Sha256.digest != some fault.plantedSha then
        fs := fs.push (finding "canary_unbound" [if (anchorForm? fault.id).isSome then fault.id else hashAnchor fault.id])
    fs := fs ++ (← folderFindings inp .bookZero packet {} planted)
    let confirm? ← match ← loadConfirm inp family packet confirms with
      | .error f => fs := fs.push f; pure none
      | .ok c => pure c
    fs := fs ++ (← auditGateFindings inp family packet planted auth confirm?)
  for c in confirms do
    if !snapshots.contains c.family then
      fs := fs.push (inputMalformed ("evidence/" ++ confirmRel) s!"a confirm of {c.family} with no first read (R840.2)")
    else if snapshots.toArray.any (fun (f, sha) => f != c.family && sha == c.answerSha) then
      fs := fs.push (finding "unbound_answer" [c.family])
  if snapshots.size == 2 then
    let independent ← A53.independence inp "bookzero" setSha "reads/bookzero/AUTHORS.tsv" (some snapshots) true
    fs := fs ++ independent.findings
  return CoreOut.ofFindings fs

def control : Control := {
  id := "BZ1", family := "read", scope := "book"
  control := "Book Zero and every unowned Lean helper have one independent seeded audit per family"
  redWhen := "void audit bytes, incomplete or unbound read, missed canary, self-read, or real veto"
  upstream := "shared Lean, first principles, cited Heath pages, audit packet and authority", release := "v1"
  edges := #[{
    id := "bookzero_read", fromPats := #["bookzero", "foundations", "companions", "axioms-doc", "index", "evidence", "policy", "evaluation", "heath:u"],
    toPat := "bookzero-audit", check := "bookzero_read", status := .built, order := 1630 }]
  routes := #[{
    check := "bookzero_read", clean := "testdata/chain/BZ1/clean", plant := "testdata/chain/BZ1/bz1-comment",
    target := "bookzero-audit", key := "void:file:Elements/Foundations/Axioms.lean" }]
  plants := (#[
    ("bz1-not-clear", "not_clear:astra"), ("bz1-missing-family", "missing_family:claude"),
    ("bz1-unbound", "unbound_answer:claude"), ("bz1-roots", "bookzero_roots"),
    ("bz1-canary-missed", "canary_missed:astra"), ("bz1-canary-unbound", "canary_unbound:CanaryA"),
    ("bz1-self-read", "self_read:claude"), ("bz1-helper", "void:file:Elements/BookI/HelperW.lean"),
    ("plant-authority-schema", "input_malformed:policy/AUTHORITY.toml"), ("bz1-no-at", "input_missing:--at"),
    ("bz1-reordered", "canary_unbound:CanaryA")
    , ("bz1-authority-future", "authority_stale:claude:veto:A")
    , ("bz1-authority-fraction", "authority_stale:claude:veto:A")
    , ("bz1-authority-retired", "authority_stale:claude:veto:A")
    , ("bz1-decimal", "canary_unbound:h548108961358")
    , ("bz1-cache-name", "void:file:Elements/Foundations/.lake/Hidden.lean")
    , ("bz1-bound-outside", "input_malformed:evidence/reads/settled/OWNER-SETTLED.tsv")
    , ("bz1-extra-author", "input_malformed:evidence/reads/bookzero/AUTHORS.tsv")
  ].map fun (name,key) => { check := "bookzero_read", fixture := "testdata/chain/BZ1/" ++ name, target := "bookzero-audit", key })
  inputs := #["units/units.json", "Elements/Foundations/**", "Elements/Figure/**", "unowned Elements/**.lean", "AXIOMS.md", "Certificate/axioms.lock", "--evidence:reads/", "--policy:AUTHORITY.toml", "--policy:FAMILIES.toml", "--at", "--heath"]
  compared := #["AXIOMS.md"].map (fun input => { check := "bookzero_read", input })
  causes := #["bookzero_roots", "missing_family", "void", "unverified", "unbound_element", "folder", "unbound_answer", "not_clear", "canary_missed", "canary_unbound", "self_read", "no_cross_family", "author_unresolved", "reader_unrecorded", "unknown_model", "family_mismatch", "joint_missing", "own_contribution", "identical_answers", "set_digest", "rubric", "captain_selection", "authority_unknown", "authority_unrelated", "authority_stale", "authority_predates_read"]
  cores := #[("bookzero_read", .global core)]
}
end V1.Controls.BZ1

/-! ## Adapter -/
-- The registry binds the shared file core.
