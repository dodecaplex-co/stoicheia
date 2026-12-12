import V1.Controls.Core
import V1.Controls.Adapt
import V1.Score
import Lean

/-! X07. No reader is launched. These bridges call the installed, compiled readers without copying them.
    W01/W04 should export these functions; see NOTES.md, Module requests. -/
namespace V1.Controls.X07
open V1 V1.Chain V1.Controls

-- The numeric component of a Lean private name cannot be written as a source identifier.
-- These expand to references to the original declarations, never to replacement parsers.
-- I0 (W03 review, "replace them with the owners' public API when W01 and W04 are merged"): `V1/Reads.lean` exports
-- checkFamilyGate, parseSettledTsv and resolveGateRubric since W01 and C1 (same bodies; resolveGateRubric's new
-- argument defaults to the old behaviour), so those three name the public declarations; the private Reads names no
-- longer exist. parseReaderFile: `V1/Score.lean` exports it since W04 (its reader, now over parseReaderText).
macro "w03GateReplay" : term =>
  pure (Lean.mkIdent `V1.checkFamilyGate)
macro "w03BookReplay" : term =>
  pure (Lean.mkIdent `V1.parseReaderFile)
macro "w03SettlementsReplay" : term =>
  pure (Lean.mkIdent `V1.parseSettledTsv)
macro "w03GateHashReplay" : term =>
  pure (Lean.mkIdent `V1.resolveGateRubric)

abbrev CheckM := ExceptT Finding IO

def canonicalRel (s : String) : Bool :=
  !s.isEmpty && !(System.FilePath.mk s).isAbsolute && !s.contains '\\' && !s.contains ':' && !s.toList.any Char.isWhitespace &&
    (s.splitOn "/").all (fun p => !p.isEmpty && p != "." && p != "..")

def readSafe (root : System.FilePath) (rel anchor : String) : IO (Except Finding String) := do
  if !canonicalRel rel then return .error (inputMalformed "path" "non-canonical relative input path")
  let mut p := root
  let mut pathPrefix := if root.isAbsolute then System.FilePath.mk "/" else System.FilePath.mk "."
  for c in root.components do
    pathPrefix := pathPrefix / c
    if ← isSymlinkPath pathPrefix then return .error (inputUnreadable anchor "symlink on input path")
  for c in rel.splitOn "/" do
    p := p / c
    try
      let m ← p.symlinkMetadata
      if m.type == .symlink then return .error (inputUnreadable anchor "symlink on input path")
      if p != root / rel && m.type != .dir then
        return .error (inputUnreadable anchor "non-directory on input path")
    catch e =>
      match e with
      | .noFileOrDirectory .. => return .error (inputMissing anchor s!"missing {anchor}")
      | _ => return .error (inputUnreadable anchor s!"cannot inspect {anchor}")
  try
    let m ← p.symlinkMetadata
    if m.type != .file then return .error (inputUnreadable anchor "input is not a regular file")
    let b ← IO.FS.readBinFile p
    let some txt := String.fromUTF8? b | return .error (inputUnreadable anchor "input is not UTF-8")
    if b.isEmpty then return .error (inputEmpty anchor "zero-byte input")
    return .ok txt
  catch _ => return .error (inputUnreadable anchor s!"cannot read {anchor}")

def evidence (inp : CoreIn) (rel : String) : CheckM String := .mk (readEvidence inp rel)
def policy (inp : CoreIn) (rel : String) : CheckM String := .mk (readPolicy inp rel)
def treeText (inp : CoreIn) (rel : String) : CheckM String := .mk (readSafe inp.tree rel rel)

/-- The original reader binds the prompt body, excluding the gate's preamble and marker. -/
def gateHash (inp : CoreIn) : CheckM String := do
  let _ ← evidence inp "reads/GATE.md"
  let some ed := inp.evidence? | throw (inputMissing "--evidence" "no evidence")
  match ← w03GateHashReplay inp.tree (some (ed / "reads/GATE.md")) with
  | .ok (some sha) =>
    if isHexLower64 sha then return sha
    else throw (inputMalformed "evidence/reads/GATE.md" "missing prompt-body marker")
  | _ => throw (inputMalformed "evidence/reads/GATE.md" "cannot bind the gate prompt body")
def malformed (a m : String) : Except Finding α := .error (inputMalformed a m)
def require (ok : Bool) (a m : String) : Except Finding Unit :=
  if ok then .ok () else malformed a m

def toml (a txt : String) : Except Finding Base.Value := parseTomlStrict a txt
/-- Structural JSON validation also rejects duplicate (including escaped) object keys. The shared
    Base reader deliberately implements last-key-wins, which is unsuitable for control evidence. -/
def json (a txt : String) : Except Finding Base.Value := do
  let _ ← (Lean.Json.parse txt).mapError (fun _ => inputMalformed a "invalid JSON")
  let cs := Base.str txt
  let mut stack : Array (Option (Array Base.Str)) := #[]
  let mut i := 0
  while i < cs.size do
    if cs[i]! == 34 then
      let (s, next) ← (Base.Json.parseString cs i).mapError (fun _ => inputMalformed a "invalid JSON string")
      require (!(s.any (fun c => 0xd800 ≤ c && c ≤ 0xdfff))) a "unpaired Unicode surrogate"
      let after := Base.Json.skip cs next
      if after < cs.size && cs[after]! == 58 then
        let some (some keys) := stack.back? | malformed a "object key outside an object"
        require (!keys.contains s) a "duplicate JSON key"
        stack := stack.set! (stack.size - 1) (some (keys.push s))
      i := next
    else
      if cs[i]! == 123 then stack := stack.push (some #[])
      else if cs[i]! == 91 then stack := stack.push none
      else if cs[i]! == 125 || cs[i]! == 93 then stack := stack.pop
      i := i + 1
  (parseJsonStr txt).mapError (fun _ => inputMalformed a "invalid JSON")
def field (a : String) (v : Base.Value) (k : String) : Except Finding String := do
  let some s := valFieldStr? v k | malformed a s!"missing string {k}"
  return s

def stringList (a : String) (v : Base.Value) (k : String) : Except Finding (Array String) := do
  let some xs := valField? v k >>= valList? | malformed a s!"missing array {k}"
  xs.mapM fun x => match valStr? x with
    | some s => pure s
    | none => malformed a s!"{k} contains a non-string"

def tables (a : String) (v : Base.Value) (k : String) : Except Finding (Array Base.Value) := do
  let some xs := valField? v k >>= valList? | malformed a s!"missing array {k}"
  require (xs.all (fun x => (valDict? x).isSome)) a s!"{k} contains a non-table"
  return xs

def unique (xs : Array String) : Bool := (xs.toList.eraseDups).length == xs.size

def atom (s : String) : Bool :=
  !s.isEmpty && !s.contains ':' && !s.contains '/' && !s.toList.any Char.isWhitespace

private def rulingItem (s : String) : Bool :=
  s.startsWith "R" && ((String.ofList (s.toList.drop 1)).splitOn ".").all
    (fun p => !p.isEmpty && p.toList.all Char.isDigit)

/-- Stable external identities: mixed-case/lowercase numeric ids use the hash of that identity text.
    This is applied to individual ids before constructing a key, never to a key or a source position. -/
def itemAnchor (s : String) : String :=
  -- A data id is not a unit reference; even a control-like or unit-like external id must not
  -- accidentally spell the owning control or target unit in a finding key.
  if s == "X07" || s == "X08" || isUnitId s then hashAnchor s
  else if atom s && (s.toList.head?.any (fun c => 'A' ≤ c && c ≤ 'Z') ||
      #["claude", "astra", "carbon"].contains s) then s
  else hashAnchor s

def finding (cause : String) (anchors : List String) (msg : String) : Finding :=
  { key := mkKey cause anchors, msg }

def finish (m : CheckM (Array Finding)) : IO CoreOut := do
  match ← m.run with
  | .ok fs => return .ofFindings fs
  | .error f => return .ofFindings #[f]

/-- Strict row shape. Header-only empty sets are allowed only by a named caller. Blank records are refused. -/
private def tableRows (a txt : String) (header : Array String) (allowEmpty : Bool) :
    Except Finding (Array (Array String)) := do
  let mut ls := (txt.replace "\r\n" "\n").splitOn "\n" |>.toArray
  if ls.back? == some "" then ls := ls.pop
  require (!ls.isEmpty && ls[0]! == String.intercalate "\t" header.toList) a "unexpected TSV header"
  let mut out := #[]
  for ln in ls.extract 1 ls.size do
    let cols := (ln.splitOn "\t").toArray
    require (!ln.isEmpty && cols.size == header.size) a "wrong TSV row width or blank record"
    require (cols.all (!·.isEmpty)) a "empty TSV field; use '-' for an absent optional value"
    out := out.push cols
  if out.isEmpty && !allowEmpty then throw (inputEmpty a "no records")
  return out

def tsv (a txt : String) (header : Array String) (allowEmpty : Bool := false) :
    Except Finding (Array (Array String)) :=
  -- I0 (CONFLICTS part 7): the parseTsvStrict twin is gone; W03 keeps its own stricter rule (no empty field, '-' for
  -- an absent value) by its own tableRows, not part 7's parseTsvStrict (which refuses only an empty last field).
  tableRows a txt header allowEmpty

def listFiles (inp : CoreIn) (rel : String) : CheckM (Array String) := do
  let paths ← ExceptT.mk (listEvidence inp rel)
  return paths.map (fun p => String.ofList (p.toList.drop 9))

/-- Audit equality removes only paired Markdown emphasis on a single capital point letter. -/
def auditForm (s : String) : String := Id.run do
  let cs := s.toList.toArray
  let mut out := ""
  let mut i := 0
  let mut codeWidth := 0
  while i < cs.size do
    if codeWidth == 0 && cs[i]! == '\\' && i + 1 < cs.size then
      out := (out.push cs[i]!).push cs[i+1]!
      i := i + 2
      continue
    if cs[i]! == '`' then
      let mut run := 0
      while i + run < cs.size && cs[i+run]! == '`' do run := run + 1
      out := out ++ String.ofList ((cs.extract i (i+run)).toList)
      if codeWidth == 0 then codeWidth := run
      else if codeWidth == run then codeWidth := 0
      i := i + run
      continue
    if codeWidth != 0 then
      out := out.push cs[i]!
      i := i + 1
      continue
    let mut width := 0
    if cs[i]! == '*' || cs[i]! == '_' then
      while i + width < cs.size && cs[i+width]! == cs[i]! do width := width + 1
    let endIdx := i + 2 * width + 1
    if 1 ≤ width && width ≤ 3 && endIdx ≤ cs.size &&
        'A' ≤ cs[i+width]! && cs[i+width]! ≤ 'Z' &&
        (Array.range width).all (fun j => cs[i+width+1+j]! == cs[i]!) &&
        (i == 0 || !cs[i-1]!.isAlphanum) && (endIdx == cs.size || !cs[endIdx]!.isAlphanum) then
      out := out.push cs[i+width]!
      i := endIdx
    else
      out := out.push cs[i]!
      i := i + 1
  return out

def auditRow (heath ours : String) : Bool := auditForm heath == auditForm ours

structure Gate where
  unit : String
  verdict : String
  complete : Bool
  score : Nat
  raw : Array (String × String)
  vetoes : Array String
  /-- GATE-v2 (R621): the veto letters the read did not test (`tested: false`); untested is not passed. -/
  untested : Array String := #[]
  doc : Base.Value
  deriving Inhabited

/-- A schema guard for raw findings. The installed readers still make the replay verdict. -/
def parseGate (a txt : String) : Except Finding Gate := do
  let d ← json a txt
  let unit ← field a d "unit"
  require (isUnitId unit) a "invalid gate unit"
  let verdict ← field a d "verdict"
  require (#["CLEAR", "NOT CLEAR"].contains verdict) a "invalid gate verdict"
  let some (.bool complete) := valField? d "complete" | malformed a "missing boolean complete"
  let some (.int sc) := valField? d "score" | malformed a "missing integer score"
  require (sc ≥ 0 && sc ≤ 100) a "score out of range"
  let some vs := valField? d "vetoes" | malformed a "missing vetoes"
  let mut raw := #[]
  let mut vetoes := #[]
  let mut untested := #[]
  for l in #["A", "B", "C", "D", "E"] do
    let some v := valField? vs l | malformed a s!"missing veto {l}"
    let some (.bool fires) := valField? v "fires" | malformed a "missing boolean fires"
    -- GATE-v2: `tested` is required there and absent in the frozen 7c450b34 form (history), where it means tested.
    match valField? v "tested" with
    | none => pure ()
    | some (.bool true) => pure ()
    | some (.bool false) => untested := untested.push l
    | some _ => malformed a "tested must be boolean"
    let ev ← field a v "evidence"
    if fires then
      require (!(trimStr ev).isEmpty) a "fired veto without evidence"
      vetoes := vetoes.push l
      raw := raw.push (s!"veto_{l}", s!"veto:{l}")
  let some fs := valField? d "findings" | malformed a "missing findings"
  for kind in #["veto", "material", "minor"] do
    let xs ← tablesOrIds a fs kind
    for (id, k) in xs do
      let kind := if kind == "veto" then k else kind
      require (atom id) a "invalid finding id"
      raw := raw.push (id, kind)
  let ss ← tables a d "supply"
  for s in ss do
    let id ← field a s "id"
    let _ ← field a s "need"
    let _ ← field a s "for"
    -- GATE-v2 (R621): `blocks_score: true` marks a supply finding that blocks a required non-veto test; "either
    -- block prevents CLEAR", so it is a blocking raw finding like `blocks: <veto>`. Absent in the frozen 7c450b34 form.
    let blocksScore ← match valField? s "blocks_score" with
      | none => pure false
      | some (.bool v) => pure v
      | some _ => malformed a "blocks_score must be boolean"
    match valField? s "blocks" with
    | some .null => if blocksScore then raw := raw.push (id, "supply")
    | some (.str b) =>
      require (#["A", "B", "C", "D", "E"].contains (Base.text b)) a "invalid blocking supply"
      raw := raw.push (id, "supply")
    | _ => malformed a "invalid supply blocks"
  require (unique (raw.map (·.1))) a "duplicate raw finding id"
  return { unit, verdict, complete, score := sc.toNat, raw, vetoes, untested, doc := d }
where
  tablesOrIds (a : String) (v : Base.Value) (k : String) : Except Finding (Array (String × String)) := do
    let some xs := valField? v k >>= valList? | malformed a s!"missing findings.{k}"
    xs.mapM fun x => do
      match valStr? x with
      | some id => return (id, "veto")
      | none =>
        let id ← field a x "id"
        let vk := (valFieldStr? x "veto").getD ""
        return (id, if vk.isEmpty then "veto" else s!"veto:{vk}")

/-- The original settlement parser and gate matcher check every evidence string as well as bound bytes.
    X08 adds authority and historical rules around these same installed functions. -/
def gateSettlementProblems (inp : CoreIn) (unit family verdict : String) : CheckM (Array String) := do
  let some ed := inp.evidence? | throw (inputMissing "--evidence" "no evidence")
  let ss ← match ← w03SettlementsReplay (ed / "reads/settled/OWNER-SETTLED.tsv") with
    | .ok ss => pure ss
    | .error _ => throw (inputMalformed "evidence/reads/settled/OWNER-SETTLED.tsv" "installed parser rejected settlements")
  let (_, probs, _) ← w03GateReplay inp.tree (ed / "reads") unit family verdict ss
  return probs

private def clauseHeading (rub line : String) : Option String := Id.run do
  let t := trimStr line
  if t.startsWith "## " then
    let s := String.ofList (t.toList.drop 3)
    if s.startsWith "gate." || s.startsWith "book." || s.startsWith "audit." then return some s
  if rub == "gate" then
    for l in #["A", "B", "C", "D", "E"] do
      if t.startsWith s!"**{l}. " then return some s!"gate.veto.{l}"
  if rub == "book" && t.startsWith "#" then
    let ts := (t.splitOn " ").filter (!·.isEmpty)
    let id := ts[1]?.getD ""
    if rubricSchedule.any (·.id == id) then return some s!"book.item.{id}"
  return none

/-- Clause digests cover their own section, excluding only leading/trailing blank lines. -/
def clauseBlocks (rub txt : String) : Array (String × String) := Id.run do
  let body := if rub == "gate" && containsSub txt "<!-- PROMPT BODY -->" then
      String.intercalate "<!-- PROMPT BODY -->" ((txt.splitOn "<!-- PROMPT BODY -->").drop 1)
    else txt
  let mut out := #[]
  let mut id := ""
  let mut lines : Array String := #[]
  for ln in (body.replace "\r\n" "\n").splitOn "\n" do
    if let some h := clauseHeading rub ln then
      if !id.isEmpty then out := out.push (id, trimStr (String.intercalate "\n" lines.toList))
      id := h
      lines := #[ln]
    else if ln.startsWith "## " then
      if !id.isEmpty then out := out.push (id, trimStr (String.intercalate "\n" lines.toList))
      id := ""
      lines := #[]
    else if !id.isEmpty then lines := lines.push ln
  if !id.isEmpty then out := out.push (id, trimStr (String.intercalate "\n" lines.toList))
  return out

private def replay (inp : CoreIn) (rub clause rel material : String) : CheckM String := do
  let txt ← evidence inp rel
  if rub == "audit" then
    let d ← json s!"evidence/{material}" (← evidence inp material)
    let h ← field s!"evidence/{material}" d "heath"
    let o ← field s!"evidence/{material}" d "ours"
    let _ ← json s!"evidence/{rel}" txt
    return if auditRow h o then "TRUE" else "FALSE"
  if rub == "book" then
    let some ed := inp.evidence? | throw (inputMissing "--evidence" "no evidence")
    let r ← match ← w03BookReplay (ed / rel) with
      | .ok r => pure r
      | .error _ => throw (inputUnreadable s!"evidence/{rel}" "book reader cannot read canonical answer")
    if !r.errors.isEmpty then throw (inputMalformed s!"evidence/{rel}" (String.intercalate "; " r.errors.toList))
    let id := clause.replace "book.item." ""
    return if r.gaps.any (·.item == id) then s!"gap:{id}" else "no_gap"
  let g ← parseGate s!"evidence/{rel}" txt
  let some ed := inp.evidence? | throw (inputMissing "--evidence" "no evidence")
  -- The gate replay reads the canonical file through the original reader. Its layout is fixed by the case.
  let p := System.FilePath.mk rel
  require (p.fileName == some (g.unit ++ ".json") &&
    (p.parent.bind (·.parent) >>= (·.fileName)) == some "gates") s!"evidence/{rel}"
    "canonical gate must be gates/family/unit.json so the original reader consumes those exact bytes"
  let fam := p.parent.bind (·.fileName) |>.getD ""
  let root := p.parent.bind (·.parent) |>.bind (·.parent) |>.getD (System.FilePath.mk "")
  let (_, probs, _) ← w03GateReplay inp.tree (ed / root) g.unit fam g.verdict #[]
  let unexpected := probs.filter (fun s => !containsSub s ": unsettled veto " && !containsSub s ": unsettled supply ")
  if !unexpected.isEmpty then throw (inputMalformed s!"evidence/{rel}" (String.intercalate "; " unexpected.toList))
  let l := clause.replace "gate.veto." ""
  return if probs.any (fun problem => containsSub problem s!": unsettled veto {l}") then "fires" else "passes"

def core (inp : CoreIn) : IO CoreOut := finish do
  let readers ← toml "policy/READERS.toml" (← policy inp "READERS.toml")
  let families ← stringList "policy/READERS.toml" readers "families"
  let authorities ← stringList "policy/READERS.toml" readers "ruling_items"
  require (families.size ≥ 2 && unique families && families.all atom) "policy/READERS.toml" "need distinct reader families"
  require (!authorities.isEmpty && unique authorities && authorities.all rulingItem) "policy/READERS.toml" "need the approved ruling-item catalog"
  let cr := "rubric-clauses.toml"
  let ca := "rubric-cases.toml"
  let clauses ← tables s!"policy/{cr}" (← toml s!"policy/{cr}" (← policy inp cr)) "clause"
  let cases ← tables s!"policy/{ca}" (← toml s!"policy/{ca}" (← policy inp ca)) "case"
  if clauses.isEmpty then throw (inputEmpty s!"policy/{cr}" "no clauses")
  if cases.isEmpty then throw (inputEmpty s!"policy/{ca}" "no cases")
  let mut fs := #[]
  let mut clauseIds := #[]
  let mut clauseRubs : Array (String × String) := #[]
  -- Read all rubrics independently of the supplied clause inventory, so deleting a rubric's entire
  -- inventory cannot turn its clauses into an unobserved empty set.
  let rubrics : Array (String × String) := #[
    ("gate", ← evidence inp "reads/GATE.md"),
    ("book", ← evidence inp "reads/rubric/RUBRIC.md"),
    ("audit", ← evidence inp "reads/rubric/AUDIT.md")]
  let gateSha ← gateHash inp
  for c in clauses do
    let id ← field s!"policy/{cr}" c "id"
    let rub ← field s!"policy/{cr}" c "rubric"
    require (#["gate", "book", "audit"].contains rub && atom id) s!"policy/{cr}" "invalid clause"
    clauseIds := clauseIds.push id
    clauseRubs := clauseRubs.push (rub, id)
    let txt := (rubrics.find? (·.1 == rub)).get!.2
    let blocks := clauseBlocks rub txt
    let expected ← field s!"policy/{cr}" c "lines_sha256"
    require (isHexLower64 expected) s!"policy/{cr}" "invalid clause digest"
    let matching := blocks.filter (·.1 == id)
    if matching.size != 1 || Base.Sha256.digest matching[0]!.2.toUTF8 != expected then
      fs := fs.push (finding "clause_drift" [itemAnchor id] "clause section missing, duplicated, or differs from its approved digest")
    for pol in #["positive", "negative"] do
      if !(cases.any fun v => valFieldStr? v "clause" == some id && valFieldStr? v "polarity" == some pol && valFieldStr? v "phase" == some "v1" && valField? v "active" != some (.bool false)) then
        fs := fs.push (finding "uncovered" [itemAnchor id, pol] "active clause has no case of this polarity")
  require (unique clauseIds) s!"policy/{cr}" "duplicate clause"
  for (rub, txt) in rubrics do
    let blocks := clauseBlocks rub txt
    let rel := if rub == "gate" then "reads/GATE.md" else if rub == "book" then "reads/rubric/RUBRIC.md" else "reads/rubric/AUDIT.md"
    if blocks.isEmpty then throw (inputEmpty s!"evidence/{rel}" "rubric has no recognized clause sections")
    for (id, _) in blocks do
      if !clauseRubs.contains (rub, id) then fs := fs.push (finding "clause_drift" [itemAnchor id] "rubric clause absent from inventory for this rubric")
  let mut ids := #[]
  let mut active := 0
  for c in cases do
    let id ← field s!"policy/{ca}" c "id"
    ids := ids.push id
    require (atom id) s!"policy/{ca}" "invalid case id"
    let clause ← field s!"policy/{ca}" c "clause"
    let some cl := clauses.find? (fun v => valFieldStr? v "id" == some clause) | throw (inputMalformed s!"policy/{ca}" "case names unknown clause")
    let rub ← field s!"policy/{cr}" cl "rubric"
    let phase ← field s!"policy/{ca}" c "phase"
    require (#["v1", "after-book-I-tag"].contains phase) s!"policy/{ca}" "invalid phase"
    let pol ← field s!"policy/{ca}" c "polarity"
    require (#["positive", "negative"].contains pol) s!"policy/{ca}" "invalid polarity"
    let enabled := (valField? c "active").getD (.bool (phase == "v1"))
    require (enabled == .bool true || enabled == .bool false) s!"policy/{ca}" "active must be boolean"
    if phase != "v1" then
      if enabled == .bool true then fs := fs.push (finding "early_rule" [itemAnchor id] "later rule counted active in v1")
      continue
    if enabled == .bool false then continue
    active := active + 1
    let expect ← field s!"policy/{ca}" c "expect"
    require ((rub == "gate" && #["fires", "passes"].contains expect) ||
      (rub == "audit" && #["TRUE", "FALSE"].contains expect) ||
      (rub == "book" && (expect == "no_gap" || expect == "gap:" ++ clause.replace "book.item." ""))) s!"policy/{ca}" "invalid expectation for this rubric"
    let positive := if rub == "gate" then "fires" else if rub == "audit" then "TRUE" else "gap:" ++ clause.replace "book.item." ""
    let negative := if rub == "gate" then "passes" else if rub == "audit" then "FALSE" else "no_gap"
    require (expect == (if pol == "positive" then positive else negative)) s!"policy/{ca}" "case polarity and expectation disagree"
    let authority ← field s!"policy/{ca}" c "authority"
    if !authorities.contains authority then fs := fs.push (finding "no_authority" [itemAnchor id] "expectation has no approved ruling item")
    let spec ← field s!"policy/{ca}" c "input"
    let [rel, sha] := spec.splitOn "@" | throw (inputMalformed s!"policy/{ca}" "input must be path@sha256")
    require (canonicalRel rel && isHexLower64 sha) s!"policy/{ca}" "invalid case material reference"
    let material ← evidence inp rel
    if Base.Sha256.digest material.toUTF8 != sha then throw (inputMalformed s!"evidence/{rel}" "case material digest mismatch")
    let txt := (rubrics.find? (·.1 == rub)).get!.2
    for fam in families do
      let ar := s!"rubric-cases/{fam}/{id}.json"
      let ansResult ← liftM (evidence inp ar).run
      let ans ← match ansResult with
        | .ok txt => pure txt
        | .error f =>
          if f.key.startsWith "input_missing:" then
            fs := fs.push f
            fs := fs.push (finding "no_answer" [itemAnchor fam, itemAnchor id] "required family answer is absent")
            continue
          else throw f
      let d ← json s!"evidence/{ar}" ans
      let rubricSha := if rub == "gate" then gateSha else Base.Sha256.digest txt.toUTF8
      if valFieldStr? d "case_sha256" != some sha || valFieldStr? d "rubric_sha256" != some rubricSha then
        fs := fs.push (finding "no_answer" [itemAnchor fam, itemAnchor id] "answer binds stale case or rubric bytes")
      else if valFieldStr? d "classification" != some expect then
        fs := fs.push (finding "misread" [itemAnchor fam, itemAnchor id] "recorded classification differs from expectation")
        if cases.any (fun later => valFieldStr? later "phase" == some "after-book-I-tag" &&
            (valFieldStr? later "input").any (fun p => (p.splitOn "@").getLast? == some sha) &&
            valFieldStr? later "expect" == valFieldStr? d "classification") then
          fs := fs.push (finding "early_rule" [itemAnchor id] "v1 answer uses the expectation of the same material under a later rule")
    let hr ← field s!"policy/{ca}" c "harness_answer"
    let supported := (rub == "audit" && clause == "audit.row.letters") ||
      (rub == "gate" && #["A", "B", "C", "D", "E"].any (fun l => clause == s!"gate.veto.{l}")) ||
      (rub == "book" && rubricSchedule.any (fun r => clause == s!"book.item.{r.id}"))
    if !supported then
      fs := fs.push (finding "harness_missing" [itemAnchor clause] "no installed classifier for this clause")
      continue
    let got ← replay inp rub clause hr rel
    if got != expect then fs := fs.push (finding "harness" [itemAnchor id] s!"installed harness derives {got}, expected {expect}")
  require (unique ids) s!"policy/{ca}" "duplicate case id"
  if active == 0 then throw (inputEmpty s!"policy/{ca}" "no active cases")
  return fs

def control : Control := {
  id := "X07", family := "edition", scope := "book"
  control := "The rubric's authorized cases agree with every family and the installed harness"
  redWhen := "drift, uncovered clause, misread, premature rule, or harness disagreement"
  upstream := "rubric cases and recorded answers", release := "all"
  note := "File tier; calls compiled original readers, no builds. The rubric join awaits W01. READERS.ruling_items is the trusted expectation catalog."
  edges := #[{ id := "rubric_cases", fromPats := #["evidence", "policy"], toPat := "rubric", check := "rubric_cases", status := .built, order := 600 }]
  routes := #[{ check := "rubric_cases", clean := "testdata/chain/X07/clean", plant := "testdata/chain/X07/plant-italics", target := "rubric", key := "misread:astra:AuditItalic" }]
  plants := #[
    { check := "rubric_cases", fixture := "testdata/chain/X07/plant-early", target := "rubric", key := "early_rule:LaterD" },
    { check := "rubric_cases", fixture := "testdata/chain/X07/plant-early-answer", target := "rubric", key := "early_rule:GateAPass" },
    { check := "rubric_cases", fixture := "testdata/chain/X07/plant-uncovered", target := "rubric", key := mkKey "uncovered" [hashAnchor "gate.veto.B", "negative"] },
    { check := "rubric_cases", fixture := "testdata/chain/X07/plant-harness", target := "rubric", key := "harness:GateAPass" },
    { check := "rubric_cases", fixture := "testdata/chain/X07/plant-missing", target := "rubric", key := "input_missing:policy/rubric-cases.toml" },
    { check := "rubric_cases", fixture := "testdata/chain/X07/plant-untrusted-corpus", target := "rubric", key := "input_missing:policy/rubric-clauses.toml" },
    { check := "rubric_cases", fixture := "testdata/chain/X07/plant-gate-body", target := "rubric", key := "no_answer:astra:GateAPass" },
    { check := "rubric_cases", fixture := "testdata/chain/X07/plant-reader-origin", target := "rubric", key := "input_malformed:evidence/reads/rubric/cases/GateAFire/gates/case/alternate.json" },
    { check := "rubric_cases", fixture := "testdata/chain/X07/plant-empty", target := "rubric", key := "input_empty:policy/rubric-cases.toml" },
    { check := "rubric_cases", fixture := "testdata/chain/X07/plant-malformed", target := "rubric", key := "input_malformed:policy/READERS.toml" },
    { check := "rubric_cases", fixture := "testdata/chain/X07/plant-unreadable", target := "rubric", key := "input_unreadable:evidence/reads/GATE.md" },
    { check := "rubric_cases", fixture := "testdata/chain/X07/plant-reordered", target := "rubric", key := "misread:astra:AuditItalic" }
    , { check := "rubric_cases", fixture := "testdata/chain/X07/plant-decimal", target := "rubric", key := mkKey "misread" ["astra", hashAnchor "external22"] }
  ]
  inputs := #["--evidence:reads/GATE.md", "--evidence:reads/rubric/", "--evidence:rubric-cases/", "--policy:READERS.toml", "--policy:rubric-clauses.toml", "--policy:rubric-cases.toml"]
  causes := #["clause_drift", "uncovered", "misread", "no_answer", "harness", "harness_missing", "early_rule", "no_authority"]
  cores := #[("rubric_cases", .global core)]
}
end V1.Controls.X07

/-! ## Adapter -/
-- File-tier functions are registered from control.cores by All.lean.
