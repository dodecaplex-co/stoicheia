import V1.Controls.A76
import V1.Controls.Adapt

namespace V1.Controls.A53
open V1 V1.Chain V1.Controls V1.Controls.A76

structure ReaderRow where
  unit : String
  family : String
  model : String
  job : String
  answerPath : String
  answerSha : String
  -- bz begin
  startedAt : String := ""
  promptPath : String := ""
  promptSha : String := ""
  -- bz end
  deriving Inhabited

structure AuthorRef where
  family : String
  model : String
  job : String
  part? : Option String
  deriving Inhabited

structure Family where
  name : String
  prefixes : Array String
  deriving Inhabited

abbrev FamilyTable := Array Family

def familyOf? (fams : FamilyTable) (model : String) : Except String String := do
  let candidates := fams.filter (fun f => f.prefixes.any (fun p => model.startsWith p))
  if candidates.size != 1 then throw "model must map to exactly one family"
  return candidates[0]!.name

def parseFamilies (v : Base.Value) : Except Finding FamilyTable := do
  let bad := inputMalformed "policy/FAMILIES.toml" "invalid family map"
  let some rows := valField? v "family" >>= valList? | throw bad
  let mut out := #[]
  let mut names : Array String := #[]
  for row in rows do
    let some name := valFieldStr? row "name" | throw bad
    let some ps := valField? row "model_prefixes" >>= valList? | throw bad
    if !canonicalId name || names.contains name || ps.isEmpty then throw bad
    let mut prefixes := #[]
    for p in ps do
      let some pre := valStr? p | throw bad
      if !canonicalId pre || prefixes.contains pre then throw bad
      prefixes := prefixes.push pre
    names := names.push name
    out := out.push { name, prefixes }
  if !names.contains "claude" || !names.contains "astra" then throw bad
  return out

/-- Public batch-local final-block reader, shared with the answer loader. -/
def finalGate (txt : String) : Except String Base.Value := do
  let mut inJson := false
  let mut body := ""
  let mut last : Option String := none
  for raw in txt.splitOn "\n" do
    let line := trimStr raw
    if !inJson && (line == "```json" || line == "``` json") then
      inJson := true
      body := ""
    else if inJson && line.startsWith "```" then
      last := some body
      inJson := false
    else if inJson then body := body ++ raw ++ "\n"
  if inJson then throw "unclosed JSON block"
  let some block := last | throw "no fenced JSON gate"
  strictJson block

private def validateAnswer (inp : CoreIn) (r : ReaderRow) (setSha : String)
    (raw : ByteArray) (actual : String) : IO (Except Finding String) := do
  let bad := ({ key := mkKey "answer_digest_mismatch" [r.family], msg := "answer, gate, binding and sidecar must bind the same captured bytes" } : Finding)
  let gateRel := s!"reads/gates/{r.family}/{r.unit}.json"
  let side ← match ← evidenceText inp s!"reads/gates/{r.family}/{r.unit}.answer.sha256" with
    | .error f => return .error f
    | .ok s => pure (trimStr s)
  if !isHexLower64 side then return .error (inputMalformed (s!"evidence/reads/gates/{r.family}/{r.unit}.answer.sha256") "invalid answer digest")
  let gate ← match ← evidenceJson inp gateRel with
    | .error f => return .error f
    | .ok v => pure v
  -- S5 wave 2, A-53 hole 2: a present gate `family` is a string; any other value is malformed, never skipped.
  if let some family := valField? gate "family" then
    if (valStr? family).isNone then
      return .error (inputMalformed ("evidence/" ++ gateRel) "gate family must be a string when present")
  let bindingRel := s!"reads/gates/{r.family}/{r.unit}.binding.toml"
  let binding ← match ← evidenceText inp bindingRel with
    | .error f => return .error f
    | .ok txt => match parseTomlStr txt with
      | .error _ => return .error (inputMalformed ("evidence/" ++ bindingRel) "invalid answer binding")
      | .ok v => pure v
  let required := #["unit", "family", "model", "job", "answer_path", "answer_sha256", "read_set_digest"]
  if required.any (fun k => (valFieldStr? binding k).all String.isEmpty) ||
      !(valFieldStr? binding "answer_sha256").any isHexLower64 ||
      !(valFieldStr? binding "read_set_digest").any isHexLower64 then
    return .error (inputMalformed ("evidence/" ++ bindingRel) "missing or invalid required answer-binding field")
  let some txt := String.fromUTF8? raw | return .error (inputUnreadable ("evidence/" ++ r.answerPath) "invalid UTF-8 answer")
  let collected ← match finalGate txt with
    | .error _ => return .error (inputMalformed ("evidence/" ++ r.answerPath) "answer has no valid final gate")
    | .ok v => pure v
  let canonicalCollected := (cjDigest collected).toOption
  let canonicalGate := (cjDigest gate).toOption
  if actual != r.answerSha || actual != side || canonicalCollected.isNone || canonicalCollected != canonicalGate ||
      valFieldStr? gate "unit" != some r.unit ||
      (valFieldStr? gate "family").any (· != r.family) ||
      valFieldStr? binding "unit" != some r.unit || valFieldStr? binding "family" != some r.family ||
      valFieldStr? binding "model" != some r.model || valFieldStr? binding "job" != some r.job ||
      valFieldStr? binding "answer_path" != some r.answerPath ||
      valFieldStr? binding "answer_sha256" != some actual ||
      valFieldStr? binding "read_set_digest" != some setSha then return .error bad
  return .ok actual

structure AnswerLoad where
  actualSha? : Option String := none
  findings : Array Finding := #[]
  deriving Inhabited

/-- Read `rel` below the evidence root from the root's real path (S5 wave 2, A-53 hole 1). `A76.readBytes` refuses a
    symlink anywhere above its root, while the resolver accepts a root reached through an alias (`/tmp`, a linked
    home) and `Core.readOutside` reads from its real path; so do these reads. Below the root every symlink and
    non-regular entry is still refused by `readBytes`. -/
private def evidenceBytes (root : System.FilePath) (rel : String) : IO (Except Finding ByteArray) := do
  let anchor := "evidence/" ++ rel
  let real ← try IO.FS.realPath root catch e =>
    match e with
    | .noFileOrDirectory .. => return .error (inputMissing anchor "evidence root absent")
    | _ => return .error (inputUnreadable anchor "evidence root unreadable")
  readBytes real rel anchor

/-- Capture exactly once. Both binding verification and cross-family comparison use this same
    immutable byte snapshot, including when fabricated sidecars make verification fail. -/
def loadAnswer (inp : CoreIn) (r : ReaderRow) (setSha : String) : IO AnswerLoad := do
  let some root := inp.evidence?
    | return { findings := #[inputMissing "--evidence" "no evidence packet"] }
  let raw ← match ← evidenceBytes root r.answerPath with
    | .error f => return { findings := #[f] }
    | .ok b => pure b
  let actual := digest raw
  let result ← validateAnswer inp r setSha raw actual
  return { actualSha? := some actual, findings := match result with | .error f => #[f] | .ok _ => #[] }

def readTable (inp : CoreIn) (rel : String) (headers : Array String) : IO (Except Finding (Array (Array String))) := do
  match ← evidenceText inp rel with
  | .error f => return .error f
  | .ok txt => return table ("evidence/" ++ rel) txt headers

private def authors (raw : String) : Except String (Array AuthorRef) := do
  let mut out := #[]
  for item in raw.splitOn ";" do
    let parts := item.splitOn "/" |>.toArray
    if (parts.size != 3 && parts.size != 4) || !(parts.extract 0 3).all canonicalId ||
        parts[3]?.any (fun p => (trimStr p).isEmpty) then throw "invalid author identity"
    out := out.push { family := parts[0]!, model := parts[1]!, job := parts[2]!, part? := parts[3]? }
  return out

-- bz begin
/-- One reader-table parser for independence and both read subjects' packet loader.
    Old six-column captures retain their schema; new launches carry prompt and time. -/
def readReaders (inp : CoreIn) : IO (Except Finding (Array ReaderRow)) := do
  let txt ← match ← evidenceText inp "reads/READERS.tsv" with | .error f => return .error f | .ok s => pure s
  let lines := (txt.replace "\r\n" "\n").splitOn "\n" |>.filter (fun s => !(trimStr s).isEmpty)
  let six := #["unit", "family", "model", "job", "answer_path", "answer_sha256"]
  let nine := #["unit", "family", "job", "model", "started_at", "answer_path", "answer_sha256", "prompt_path", "prompt_sha256"]
  let header := if lines.head? == some (String.intercalate "\t" six.toList) then six else nine
  let rs ← match table "evidence/reads/READERS.tsv" (String.intercalate "\n" lines) header with
    | .error f => return .error f | .ok rs => pure rs
  return .ok (rs.map fun r => if header == six then
    { unit := r[0]!, family := r[1]!, model := r[2]!, job := r[3]!, answerPath := r[4]!, answerSha := r[5]! }
    else { unit := r[0]!, family := r[1]!, job := r[2]!, model := r[3]!, startedAt := r[4]!, answerPath := r[5]!, answerSha := r[6]!, promptPath := r[7]!, promptSha := r[8]! })

/-- A-53's independence computation, shared by unit reads and the Book Zero audit.
    Supplied digests are the immutable answer snapshots already authenticated by E19. -/
def independence (inp : CoreIn) (subject setSha : String)
    (authorRel : String := "reads/AUTHORS.tsv")
    (snapshots? : Option (Std.HashMap String String) := none)
    (localSubjectOnly : Bool := false) : IO CoreOut := do
  let fams ← match ← policyToml inp "FAMILIES.toml" with
    | .error f => return CoreOut.ofFindings #[f]
    | .ok v => match parseFamilies v with
      | .error f => return CoreOut.ofFindings #[f]
      | .ok fs => pure fs
  let authorRows ← match ← readTable inp authorRel #["unit", "status", "authors", "evidence"] with
    | .error f => return CoreOut.ofFindings #[f]
    | .ok rs => pure rs
  let readers ← match ← readReaders inp with
    | .error f => return CoreOut.ofFindings #[f]
    | .ok rs => pure rs
  let readerRows := readers.map fun r => #[r.unit, r.family, r.model, r.job, r.answerPath, r.answerSha]
  let known := (inp.units.map (·.short)).push "bookzero"
  let knownAuthors := if localSubjectOnly then #[subject] else inp.units.map (·.short)
  if localSubjectOnly && (authorRows.size != 1 || authorRows.any (·[0]! != subject)) then
    return CoreOut.ofFindings #[inputMalformed ("evidence/" ++ authorRel) "local authors table must name exactly its read subject"]
  for row in authorRows do
    if !knownAuthors.contains row[0]! then
      return CoreOut.ofFindings #[inputMalformed ("evidence/" ++ authorRel) "unknown author unit"]
  for row in readerRows do
    if !known.contains row[0]! || !(#["claude", "astra"].contains row[1]!) then
      return CoreOut.ofFindings #[inputMalformed "evidence/reads/READERS.tsv" "unknown reader unit/family"]
  let mut fs : Array Finding := #[]
  let emit := fun cause anchors => ({ key := mkKey cause anchors, msg := cause } : Finding)
  let own := authorRows.filter (fun r => r[0]! == subject)
  if own.size != 1 then return CoreOut.ofFindings #[emit "author_unresolved" []]
  let ar := own[0]!
  if ar[1]! != "resolved" && ar[1]! != "unresolved" then
    return CoreOut.ofFindings #[inputMalformed ("evidence/" ++ authorRel) "invalid author status"]
  let aa ← match authors ar[2]! with
    | .error _ => return CoreOut.ofFindings #[inputMalformed ("evidence/" ++ authorRel) "invalid author list"]
    | .ok a => pure a
  let mut authorFamilies : Array String := #[]
  if ar[1]! == "unresolved" then fs := fs.push (emit "author_unresolved" [])
  for a in aa do
    match familyOf? fams a.model with
    | .error _ => fs := fs.push (emit "author_unresolved" [])
    | .ok fam =>
      if fam != a.family then fs := fs.push (emit "author_unresolved" [])
      if !authorFamilies.contains fam then authorFamilies := authorFamilies.push fam
  if ar[3]! == "-" then
    if !inp.fixtureMode then fs := fs.push (emit "author_unresolved" [])
  else
    match ar[3]!.splitOn "=" with
    | [path, sha] =>
      if !isHexLower64 sha || !canonicalRel path then
        fs := fs.push (inputMalformed ("evidence/" ++ authorRel) "invalid provenance binding")
      else if let some root := inp.evidence? then
        match ← evidenceBytes root path with
        | .error f => fs := fs.push f
        | .ok b => if digest b != sha then fs := fs.push (emit "author_unresolved" [])
    | _ => fs := fs.push (inputMalformed ("evidence/" ++ authorRel) "invalid provenance binding")
  let mut readers : Array ReaderRow := #[]
  let mut actualAnswers : Array String := #[]
  for fam in #["claude", "astra"] do
    let rows := readerRows.filter (fun r => r[0]! == subject && r[1]! == fam)
    if rows.size != 1 then
      fs := fs.push (emit "reader_unrecorded" [fam])
      if authorFamilies.size > 1 then fs := fs.push (emit "joint_missing" [fam])
      if rows.size > 1 then fs := fs.push (inputMalformed "evidence/reads/READERS.tsv" "duplicate reader identity")
      continue
    let rr := rows[0]!
    let r : ReaderRow := { unit := rr[0]!, family := rr[1]!, model := rr[2]!, job := rr[3]!, answerPath := rr[4]!, answerSha := rr[5]! }
    readers := readers.push r
    if !isHexLower64 r.answerSha || !canonicalRel r.answerPath || !canonicalId r.job || !canonicalId r.model then
      fs := fs.push (inputMalformed "evidence/reads/READERS.tsv" "invalid answer path or full digest")
      continue
    match familyOf? fams r.model with
    | .error _ => fs := fs.push (emit "unknown_model" [hashAnchor r.model])
    | .ok f => if f != fam then fs := fs.push (emit "family_mismatch" [fam])
    if aa.any (·.job == r.job) then fs := fs.push (emit "self_read" [fam])
    if authorFamilies.size > 1 && aa.any (fun a => a.family == fam && a.job == r.job) then
      fs := fs.push (emit "own_contribution" [fam])
    let loaded ← match snapshots? with
      | none => loadAnswer inp r setSha
      | some ss => pure ({ actualSha? := ss[fam]?, findings := if ss.contains fam then #[] else #[emit "reader_unrecorded" [fam]] } : AnswerLoad)
    if let some actual := loaded.actualSha? then actualAnswers := actualAnswers.push actual
    fs := fs ++ loaded.findings
  if authorFamilies.size == 1 && !readers.any (fun r => r.family != authorFamilies[0]!) then
    fs := fs.push (emit "no_cross_family" [])
  if actualAnswers.size == 2 && actualAnswers[0]! == actualAnswers[1]! then
    fs := fs.push (emit "identical_answers" [])
  return CoreOut.ofFindings fs

def core (inp : CoreIn) (u : BookIUnit) : IO CoreOut := do
  let rows ← match ← readTable inp "reads/UNITS.tsv" #["unit", "read_set_digest", "claude", "astra"] with
    | .error f => return CoreOut.ofFindings #[f] | .ok rs => pure rs
  if rows.size != inp.units.size then
    return CoreOut.ofFindings #[inputMalformed "evidence/reads/UNITS.tsv" "unit row coverage differs from candidate"]
  let ur := rows.filter (fun r => r[0]! == u.short)
  if ur.size != 1 || !isHexLower64 ur[0]![1]! then
    return CoreOut.ofFindings #[inputMalformed "evidence/reads/UNITS.tsv" "unit missing or duplicated"]
  let setText ← match ← evidenceText inp s!"reads/read-sets/{u.short}.txt" with
    | .error f => return CoreOut.ofFindings #[f] | .ok s => pure s
  match readSet (s!"evidence/reads/read-sets/{u.short}.txt") setText with
  | .error f => return CoreOut.ofFindings #[f] | .ok _ => pure ()
  let out ← independence inp u.short ur[0]![1]!
  if digest setText.toUTF8 != ur[0]![1]! then
    return out ++ CoreOut.ofFindings #[inputMalformed "evidence/reads/UNITS.tsv" "read-set digest differs"]
  return out

-- bz end
def control : Control := {
  id := "A-53", family := "read", scope := "unit"
  control := "Required reads are independent of every author job, with cross-family coverage"
  redWhen := "unresolved authors, self-reads, missing families, or copied/incorrectly bound answers"
  upstream := "authors, readers, captured answers, gates and families", release := "v1"
  edges := #[{
    id := "read_independence", fromPats := #["read:u:claude", "read:u:astra", "proof:u", "readfolder:u", "evidence", "policy"],
    toPat := "clear:u", check := "read_independence", status := .built, order := 520 }]
  routes := #[{
    check := "read_independence", clean := "testdata/chain/A-53/clean", plant := "testdata/chain/A-53/plant-self",
    target := "clear:I.1", key := "self_read:claude" }]
  plants := (#[
    ("joint", "joint_missing:astra"), ("unresolved", "author_unresolved"),
    ("copied", "identical_answers"), ("forged", "answer_digest_mismatch:astra"),
    ("missing-answer", "input_missing:evidence/reads/answers/astra/I.1.md"),
    ("binding", "answer_digest_mismatch:astra"), ("unknown-model", "unknown_model:h981b45df63fd"),
    ("family", "family_mismatch:claude"), ("duplicate", "input_malformed:evidence/reads/READERS.tsv"),
    ("empty-authors", "input_empty:evidence/reads/AUTHORS.tsv"),
    ("missing-policy", "input_missing:--policy"),
    ("unreadable", "input_unreadable:evidence/reads/answers/astra/I.1.md"), ("reordered", "self_read:claude"),
    ("decimal-anchor", "unknown_model:h548108961358"), ("no-evidence", "input_missing:--evidence"),
    ("job-malformed", "input_malformed:evidence/reads/READERS.tsv")
  ].map fun (name, key) => {
      check := "read_independence", fixture := "testdata/chain/A-53/plant-" ++ name,
      target := "clear:I.1", key })
  inputs := #["units/units.json", "--evidence:reads/", "--policy:FAMILIES.toml"]
  causes := #["author_unresolved", "unknown_model", "family_mismatch", "reader_unrecorded", "answer_digest_mismatch",
    "self_read", "no_cross_family", "joint_missing", "own_contribution", "identical_answers"]
  cores := #[("read_independence", .unit core)]
}
end V1.Controls.A53

/-! ## Adapter -/
-- The frozen fileCoreAdapter binds control.cores.
