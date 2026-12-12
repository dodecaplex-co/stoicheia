import V1.Controls.Core
import V1.Controls.Shared.BuildInputs
import V1.Controls.Adapt
import V1.Controls.Shared.TreeInputs

namespace V1.Controls.A38
open V1 V1.Chain V1.Controls

/-! ## Core -/

-- TWIN of A23.lean, A28.lean, A38.lean `stageCopy` (review-b1 X-1; MERGE-RULES M6: `Shared/Work.lean` at the next
-- interface change). The judged tree's folders and regular files, never its build products (`.lake`) or repository
-- (`.git`), copied into a private folder outside it; a symlink or special file is not copied (the build then fails
-- closed). Nothing is written under the judged tree.
private partial def stageCopy (src dst : System.FilePath) (top : Bool := true) : IO Unit := do
  IO.FS.createDirAll dst
  for e in ← src.readDir do
    if top && (e.fileName == ".lake" || e.fileName == ".git") then continue
    let md ← e.path.symlinkMetadata
    match md.type with
    | .dir => stageCopy e.path (dst / e.fileName) false
    | .file => IO.FS.writeBinFile (dst / e.fileName) (← IO.FS.readBinFile e.path)
    | _ => pure ()
-- s5-w2 (A-38 F2): A-38 no longer calls `stageCopy`, which copies the whole tree (`.v1-inputs/`, `v1/`, a root
-- `.v1-work` file and every undeclared file included); `fresh` stages only its declared inputs (`stageDeclared`).
-- `stageCopy` stays byte for byte while A23.lean and A28.lean name it as their twin, until `Shared/Work.lean`.

private def stageAnchor (rel : String) : String :=
  if rel.contains ':' || (anchorForm? rel).isNone then hashAnchor rel else rel

/-- s5-w2 (A-38 F2): stage A-38's declared build inputs only, into `stage` outside the judged tree: `lakefile.toml`,
    `lean-toolchain`, `lake-manifest.json` when present, and each `Elements/**/*.lean` (sorted walk), each read as
    UTF-8 first. An unreadable folder, a symlink or special Lean source, or an unreadable or non-UTF-8 one is
    `input_unreadable:<rel>`, never an uncaught error or `facts_unavailable`. Nothing else of the tree is read. -/
private def stageDeclared (inp : CoreIn) (stage : System.FilePath) : IO (Except Finding Unit) := do
  for rel in #["lakefile.toml", "lean-toolchain", "lake-manifest.json"] do
    if rel == "lake-manifest.json" && !(← isRegularFile (inp.tree / rel)) then continue
    match ← inp.readDeclared rel with
    | .error f => return .error f
    | .ok s => IO.FS.writeFile (stage / rel) s
  let entries ← try walkTreeEntries (inp.tree / "Elements") [] [] true catch e =>
    return .error (inputUnreadable "Elements" s!"Elements: {e}")
  for (sub, kind) in entries do
    if !sub.endsWith ".lean" then continue
    let rel := "Elements/" ++ sub
    if kind != .file then return .error (inputUnreadable (stageAnchor rel) s!"{rel}: symlink or special Lean source")
    match ← readUtf8File (inp.tree / rel) with
    | .error e => return .error (inputUnreadable (stageAnchor rel) s!"{rel}: {e}")
    | .ok txt =>
      let dst := stage / rel
      if let some parent := dst.parent then IO.FS.createDirAll parent
      IO.FS.writeFile dst txt
  return .ok ()

structure Assertion where
  item : String
  unitName : String
  rule : String
  label : String
  lockMention : String
  deriving Inhabited
structure Facts where
  axioms : Array String
  deriving Inhabited

private def cells (line : String) : Array String :=
  ((trimStr line).splitOn "|").toArray |>.map trimStr
private def ruleIn (s rule : String) : Bool :=
  containsSub s ("`" ++ rule ++ "`") || containsSub s ("`Elements." ++ rule ++ "`")
private def mentionsName (s name : String) : Bool :=
  ((s.toList.splitOnP (fun c => !(c.isAlphanum || c == '_' || c == '.' || c == '\''))).map String.ofList).contains name

/-- Assertions about the rendered certificate, with fresh Lean axioms and all record overlap names
    (each row's `rule` and optional `also`) supplied as plain data. -/
def judge (a : Assertion) (certificate lockStatement : String) (recordRules : Array String) (facts : Facts) : CoreOut := Id.run do
  let mut fs := #[]
  let mut hasBookHeader := false
  let mut curHeaders : Array String := #[]
  let mut rows : Array (Array String × Array String) := #[]
  let mut inFence := false
  let mut inShared := false
  let mut sharedFound := false
  let mut sharedTable := false
  let mut sharedStepCol : Option Nat := none
  let mut sharedRule := false
  for line in certificate.splitOn "\n" do
    let t := trimStr line
    if t.startsWith "```" || t.startsWith "~~~" then
      inFence := !inFence
      curHeaders := #[]
      sharedStepCol := none
      continue
    if inFence then continue
    if t.startsWith "# " || t.startsWith "## " then
      curHeaders := #[]
      sharedStepCol := none
      inShared := containsSub t "The shared steps"
      if inShared then sharedFound := true
    if t.startsWith "|" then
      let cs := cells t
      if inShared then
        if let some si := cs.findIdx? (· == "Step") then
          sharedTable := true
          sharedStepCol := some si
        else if let some cell := cs[sharedStepCol.getD 1]? then
          let step := trimStr ((Links.headingText cell).toOption.getD cell)
          if ruleIn cell a.rule || mentionsName step a.rule || mentionsName step ("Elements." ++ a.rule) then sharedRule := true
      else if cs.contains "Prop" && cs.contains "Tacit rules (how many)" then
        hasBookHeader := true
        curHeaders := cs
      else if !curHeaders.isEmpty then
        if let some pi := curHeaders.findIdx? (· == "Prop") then
          if (cs[pi]?.getD "").startsWith ("[" ++ a.unitName ++ "](") || cs[pi]?.getD "" == a.unitName then
            rows := rows.push (curHeaders, cs)
    else
      curHeaders := #[]
      sharedStepCol := none
  if !hasBookHeader || !sharedFound || !sharedTable then
    fs := fs.push (inputMalformed "CERTIFICATE.md" "missing Book I header or The shared steps section")
  if rows.isEmpty then fs := fs.push { key := "row_missing", msg := s!"no row for {a.unitName}" }
  else if rows.size != 1 then fs := fs.push (inputMalformed "CERTIFICATE.md" s!"duplicate row for {a.unitName}")
  else
    let (headers, row) := rows[0]!
    if row.size != headers.size then fs := fs.push (inputMalformed "CERTIFICATE.md" "wrong table column count")
    else
      let tacit := row[(headers.findIdx? (· == "Tacit rules (how many)")).getD 0]!
      if !ruleIn tacit a.rule then fs := fs.push { key := "not_named", msg := s!"{a.unitName}: tacit cell does not name `{a.rule}`" }
      if !containsSub tacit a.label then fs := fs.push { key := "area_not_named", msg := s!"{a.unitName}: tacit cell lacks '{a.label}'" }
      for h in #["Lean cites", "Heath's references"] do
        if let some i := headers.findIdx? (· == h) then
          if containsSub row[i]! a.rule then fs := fs.push { key := "presented_as_proved:cites", msg := s!"{a.rule} appears under {h}" }
        else fs := fs.push (inputMalformed "CERTIFICATE.md" s!"missing column {h}")
  if sharedRule then fs := fs.push { key := "presented_as_proved:shared-steps", msg := s!"{a.rule} is listed as a proved shared step" }
  if lockStatement.isEmpty || !mentionsName lockStatement a.lockMention then fs := fs.push { key := "lock_no_area", msg := "locked superposition statement lacks the required area constant" }
  if !facts.axioms.contains a.rule && !facts.axioms.contains ("Elements." ++ a.rule) then fs := fs.push { key := "facts_no_rule", msg := s!"fresh {a.unitName} axioms omit {a.rule}" }
  if !recordRules.any (fun rule => rule == a.rule || rule == "Elements." ++ a.rule) then fs := fs.push { key := "record_differs", msg := "record overlap names another rule" }
  return .ofFindings fs

private def assertion (s : String) : Except String Assertion := do
  let d ← parseTomlStr s
  let some xs := valField? d "assert" >>= valList? | throw "missing [[assert]]"
  if xs.size != 1 then throw "expected exactly the R145.3 assertion"
  let r := xs[0]!
  let some item := valFieldStr? r "item" | throw "missing item"
  let some unitName := valFieldStr? r "unit" | throw "missing unit"
  let some rule := valFieldStr? r "rule" | throw "missing rule"
  let some label := valFieldStr? r "label" | throw "missing label"
  let some lockMention := valFieldStr? r "lock_must_mention" | throw "missing lock_must_mention"
  if item != "R145.3" || !unitName.startsWith "I." || rule != "Tacit.superposition" || (trimStr label).isEmpty || (trimStr lockMention).isEmpty then throw "invalid R145.3 assertion"
  return { item, unitName, rule, label, lockMention }

/-- The record schema permits one `[overlap]` or an array of `[[overlap]]` tables. Validate
    every row before judging any match, including the optional list of further rule names. -/
private def recordRules (rd : Base.Value) : Except String (Array String) := do
  let some overlap := valField? rd "overlap" | throw "missing string overlap.rule"
  let rows ← match overlap with
    | .dict _ => pure #[overlap]
    | .list xs => pure xs
    | _ => throw "missing string overlap.rule"
  if rows.isEmpty then throw "missing string overlap.rule"
  let mut rules := #[]
  for row in rows do
    let some rule := valFieldStr? row "rule" | throw "missing string overlap.rule"
    rules := rules.push rule
    if let some also := valField? row "also" then
      let some xs := valList? also | throw "overlap.also must be a list of strings"
      for x in xs do
        let some name := valStr? x | throw "overlap.also must be a list of strings"
        rules := rules.push name
  return rules

private def fresh (inp : CoreIn) (u : BookIUnit) : IO (Except CoreOut Facts) := do
  let rel := s!"Elements/BookI/Prop{pad2 u.num}.lean"
  match ← inp.readDeclared rel with
  | .error f => return .error (.ofFindings #[f])
  | .ok s => if (trimStr s).isEmpty then return .error (.ofFindings #[inputEmpty rel "empty Lean source"])
  -- review-b1 X-1 (ADAPT A-38 item 3), until the tier-lean step lands: build in a private copy outside the judged
  -- tree, removed afterwards; nothing is written under `inp.tree`. The copy holds the declared inputs only (s5-w2).
  if let .error f ← Shared.validateBuildInputs inp.tree then return .error (.ofFindings #[f])
  IO.FS.withTempDir fun stage => do
    if let .error f ← stageDeclared inp stage then return .error (.ofFindings #[f])
    let work := stage / ".v1-work/A38"
    IO.FS.createDirAll work
    IO.FS.writeFile (work / "Probe.lean") (s!"import Elements.BookI.Prop{pad2 u.num}\nimport Lean\nopen Lean\nrun_cmd do\n  let env ← getEnv\n  unless env.contains `Elements.BookI.Prop{u.num} do throwError \"missing main theorem\"\n  let axs ← collectAxioms `Elements.BookI.Prop{u.num}\n  IO.println (\"V1-A38\\t\" ++ (Json.arr (axs.map (fun n => Json.str n.toString))).compress)\n")
    for (step, args) in #[("a38_build", #["build", s!"Elements.BookI.Prop{pad2 u.num}"]), ("a38_facts", #["env", "lean", ".v1-work/A38/Probe.lean"])] do
      let limit ← resolveStepTimeoutMs step inp.timeoutMs? inp.stepTimeouts
      let r ← runProcTimed "lake" args (some stage) (timeoutMs? := some limit)
      if r.timedOut then return .error (.ofTimeout step "fresh axiom collection exceeded limit")
      if r.exitCode != 0 then return .error (.ofFindings #[{ key := "facts_unavailable", msg := s!"{step} exit {r.exitCode}: {clipStr (r.stderr ++ r.stdout) 240}" }])
      if step == "a38_facts" then
        let ls := (r.stdout.splitOn "\n").filter (·.startsWith "V1-A38\t")
        if ls.length != 1 then return .error (.ofFindings #[inputMalformed "fresh_facts" "expected one axiom table"])
        let .ok d := parseJsonStr ((ls[0]!.drop 7).toString) | return .error (.ofFindings #[inputMalformed "fresh_facts" "bad JSON"])
        let some xs := valList? d | return .error (.ofFindings #[inputMalformed "fresh_facts" "not an axiom array"])
        if xs.any (fun x => (valStr? x).isNone) then return .error (.ofFindings #[inputMalformed "fresh_facts" "nonstring axiom"])
        return .ok { axioms := xs.filterMap valStr? }
    return .error (.ofFindings #[{ key := "facts_unavailable", msg := "no fresh axioms" }])

def core (inp : CoreIn) : IO CoreOut := Shared.withTreeInputs inp do
  let anchor := "policy/CERT-ASSERTIONS.toml"
  let some pd := inp.policy? | return .ofFindings #[inputMissing "--policy" "pass --policy DIR"]
  if !(← isRegularFile (pd / "CERT-ASSERTIONS.toml")) then return .ofFindings #[inputMissing anchor "missing certificate assertion policy"]
  let ptxt ← match ← readUtf8File (pd / "CERT-ASSERTIONS.toml") with
    | .ok s => pure s | .error e => return .ofFindings #[inputUnreadable anchor e]
  if (trimStr ptxt).isEmpty then return .ofFindings #[inputEmpty anchor "empty policy"]
  let a ← match assertion ptxt with
    | .ok a => pure a | .error e => return .ofFindings #[inputMalformed anchor e]
  let some u := inp.units.find? (·.short == a.unitName) | return .ofFindings #[inputMalformed anchor "assertion unit is not in units/units.json"]
  let recRel := s!"review/I/{pad2 u.num}.toml"
  let mut texts := #[]
  let mut fs := #[]
  for rel in #["CERTIFICATE.md", "Certificate/axioms.lock", recRel] do
    match ← inp.readDeclared rel with
    | .error f => fs := fs.push f; texts := texts.push ""
    | .ok s =>
      if (trimStr s).isEmpty then fs := fs.push (inputEmpty rel "empty input")
      texts := texts.push s
  if !fs.isEmpty then return .ofFindings fs
  let ld ← match parseTomlStr texts[1]! with
    | .ok d => pure d | .error e => return .ofFindings #[inputMalformed "Certificate/axioms.lock" e]
  let some axs := valField? ld "axioms" >>= valDict? | return .ofFindings #[inputMalformed "Certificate/axioms.lock" "missing [axioms]"]
  if axs.isEmpty then return .ofFindings #[inputEmpty "Certificate/axioms.lock" "empty [axioms]"]
  if axs.any (fun (_, v) => (valStr? v).isNone) then return .ofFindings #[inputMalformed "Certificate/axioms.lock" "nonstring axiom statement"]
  let ruleEntries := axs.filter (fun (k, _) => k == a.rule || k == "Elements." ++ a.rule)
  if ruleEntries.size > 1 then return .ofFindings #[inputMalformed "Certificate/axioms.lock" s!"duplicate lock entry for {a.rule}"]
  let statement := (ruleEntries[0]?.bind (fun (_, v) => valStr? v)).getD ""
  let rd ← match parseTomlStr texts[2]! with
    | .ok d => pure d | .error e => return .ofFindings #[inputMalformed recRel e]
  let rules ← match recordRules rd with
    | .ok rules => pure rules | .error e => return .ofFindings #[inputMalformed recRel e]
  let facts ← match ← fresh inp u with
    | .ok f => pure f | .error e => return e
  return judge a texts[0]! statement rules facts

def control : Control := {
  id := "A-38", family := "edition", scope := "book", control := "Certificate names area-preserving superposition"
  redWhen := "certificate misstates superposition or disagrees with lock, fresh axioms or record", upstream := "certificate, foundations, record, policy and Lean proof", release := "all"
  note := "Its own control (MERGE-RULES M5, captain): owns certificate_assertions, X03 does not fold it. No reordering plant (ADAPT E-e): CERT-ASSERTIONS.toml allows exactly one row"
  edges := #[{ id := "certificate_assertions", check := "certificate_assertions", fromPats := #["facts", "facts:u", "record:u", "foundations", "policy", "proof:u"], toPat := "certificate", status := .built, order := 350 }]
  routes := #[{ check := "certificate_assertions", clean := "testdata/chain/A-38/clean", plant := "testdata/chain/A-38/plant-area", target := "certificate", key := "area_not_named" }]
  plants := #[
    { check := "certificate_assertions", fixture := "testdata/chain/A-38/plant-proved-plain", target := "certificate", key := "presented_as_proved:shared-steps" },
    { check := "certificate_assertions", fixture := "testdata/chain/A-38/plant-policy-file-missing", target := "certificate", key := "input_missing:policy/CERT-ASSERTIONS.toml" },
    { check := "certificate_assertions", fixture := "testdata/chain/A-38/plant-lean-missing", target := "certificate", key := "input_missing:Elements/BookI/Prop01.lean" },
    { check := "certificate_assertions", fixture := "testdata/chain/A-38/plant-policy-unreadable", target := "certificate", key := "input_unreadable:policy/CERT-ASSERTIONS.toml" },
    { check := "certificate_assertions", fixture := "testdata/chain/A-38/plant-record-unreadable", target := "certificate", key := "input_unreadable:review/I/01.toml" },
    { check := "certificate_assertions", fixture := "testdata/chain/A-38/plant-lock-unreadable", target := "certificate", key := "input_unreadable:Certificate/axioms.lock" },
    { check := "certificate_assertions", fixture := "testdata/chain/A-38/plant-proved", target := "certificate", key := "presented_as_proved:shared-steps" },
    { check := "certificate_assertions", fixture := "testdata/chain/A-38/plant-lock", target := "certificate", key := "lock_no_area" },
    { check := "certificate_assertions", fixture := "testdata/chain/A-38/plant-policy-missing", target := "certificate", key := "input_missing:--policy" },
    { check := "certificate_assertions", fixture := "testdata/chain/A-38/plant-certificate-missing", target := "certificate", key := "input_missing:CERTIFICATE.md" },
    { check := "certificate_assertions", fixture := "testdata/chain/A-38/plant-lock-missing", target := "certificate", key := "input_missing:Certificate/axioms.lock" },
    { check := "certificate_assertions", fixture := "testdata/chain/A-38/plant-record-missing", target := "certificate", key := "input_missing:review/I/01.toml" },
    { check := "certificate_assertions", fixture := "testdata/chain/A-38/plant-unreadable", target := "certificate", key := "input_unreadable:CERTIFICATE.md" },
    { check := "certificate_assertions", fixture := "testdata/chain/A-38/plant-malformed", target := "certificate", key := "input_malformed:policy/CERT-ASSERTIONS.toml" },
    { check := "certificate_assertions", fixture := "testdata/chain/A-38/plant-empty", target := "certificate", key := "input_empty:CERTIFICATE.md" }]
  inputs := #["lakefile.toml", "lean-toolchain", "lakefile.lean", "lake-manifest.json", "CERTIFICATE.md", "Certificate/axioms.lock", "review/I/NN.toml", "Elements/**/*.lean", "--policy:CERT-ASSERTIONS.toml"]
  causes := #["row_missing", "not_named", "area_not_named", "presented_as_proved", "lock_no_area", "facts_no_rule", "record_differs", "facts_unavailable"]
  cores := #[("certificate_assertions", .global core)]
}
end V1.Controls.A38

/-! ## Adapter -/
