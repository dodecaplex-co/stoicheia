import V1.Controls.P01
namespace V1.Controls.P08
open V1 V1.Chain V1.Controls Process Lean
private def finding := Process.findingFor "P08"

/- Types and pure check below moved verbatim from ports/Coverage.lean.
   Loader replaces the old layout fallbacks; legacy diagnostics remain in messages. -/
namespace Coverage
structure Item where
  item : String
  kind : String
  release : String
  status : String
  deriving BEq

structure Control where
  id : String
  covers : List String
  /-- R584.5 (23 Nov 2026): only a control that exists and runs covers a requirement; a mapping to an ABSENT
  control is not enforcement. -/
  working : Bool := true

/-- A registry status that names a control that exists: built, present in v1's chain, or running elsewhere. -/
def workingStatus (allowed : List String) (s : String) : Bool :=
  allowed.any (fun p => s.startsWith p)

structure Mark where
  item : String
  mark : String
  reason : String
  seen : String
  src : String := "MARKS.tsv"

structure Failure where
  item : String
  why : String
  detail : String := ""

structure Input where
  items : Array Item := #[]
  controls : Array Control := #[]
  marks : Array Mark := #[]
  rulings : Std.HashSet String := {}
  bad : Array Failure := #[]

structure Report where
  standing : Nat := 0
  covered : Nat := 0
  marked : Nat := 0
  bad : Array Failure := #[]
  notes : Array String := #[]

def trim (s : String) : String := s.trimAscii.toString

/-- Keep each diagnostic on one physical line, including parser/IO errors. -/
def oneLine (s : String) : String :=
  String.ofList (s.toList.map fun c => if c == '\n' || c == '\r' || c == '\t' then ' ' else c)

def Failure.render (f : Failure) : String :=
  s!"RED {oneLine f.item} {f.why}" ++
    (if f.detail.isEmpty then "" else s!" ({oneLine f.detail})")

def Report.summary (r : Report) : String :=
  s!"p08: {r.standing} standing, {r.covered} covered, {r.marked} marked, {r.bad.size} red; " ++
    (if r.bad.isEmpty then "PASS" else "FAIL")

def Report.exitCode (r : Report) : UInt32 := if r.bad.isEmpty then 0 else 1

def standing (it : Item) : Bool :=
  (it.kind == "rule" || it.kind == "preference") && it.status == "in-force"

def inRelease (it : Item) (v1 : Bool) : Bool :=
  !v1 || it.release == "v1" || it.release == "all"

/-- Coverage is membership in covers, independent of control kind/release.
Counts are distinct standing items in the selected release; C and M can overlap.
Input-integrity failures remain failures regardless of the release filter. -/
def check (input : Input) (v1 : Bool := false) : Report := Id.run do
  let mut r : Report := { bad := input.bad }
  if input.items.isEmpty then
    r := { r with bad := r.bad.push ⟨"ledger", "empty-ledger", "no valid items"⟩ }
  if input.controls.isEmpty then
    r := { r with bad := r.bad.push ⟨"registry", "empty-registry", "no valid controls"⟩ }
  let mut ids : Std.HashSet String := {}
  for it in input.items do ids := ids.insert it.item
  let mut covered : Std.HashSet String := {}
  for c in input.controls do
    for id in c.covers do
      if !ids.contains id then
        r := { r with bad := r.bad.push ⟨id, "dangling-cover", s!"control {c.id}"⟩ }
      if c.working then covered := covered.insert id
  let mut marked : Std.HashSet String := {}
  for m in input.marks do
    let hasReason := !(trim m.reason).isEmpty
    let knownSeen := input.rulings.contains m.seen
    if !hasReason then
      r := { r with bad := r.bad.push ⟨m.item, "empty-mark-reason", m.src⟩ }
    if !knownSeen then
      r := { r with bad := r.bad.push ⟨m.item, "unknown-seen", s!"{m.src}: {m.seen}"⟩ }
    if hasReason && knownSeen then marked := marked.insert m.item
  let mut counted : Std.HashSet String := {}
  for it in input.items do
    if !standing it || counted.contains it.item then continue
    counted := counted.insert it.item
    let c := covered.contains it.item
    let m := marked.contains it.item
    if !inRelease it v1 then
      let note := s!"INFO {it.item} release={it.release}; outside v1; covered={c}, marked={m}"
      r := { r with notes := r.notes.push note }
      continue
    r := { r with
      standing := r.standing + 1
      covered := r.covered + (if c then 1 else 0)
      marked := r.marked + (if m then 1 else 0) }
    if !c && !m then
      r := { r with bad := r.bad.push ⟨it.item, "unmapped-standing", "neither covered nor marked"⟩ }
  return r

end Coverage

-- Local canonical projection pending B-107's export; order is declared in the pinned TOML.
def emitRegistryTsv (doc : Base.Value) : Except Finding String := do
  let a := "checker/chain/REGISTRY.toml"
  if valFieldStr? doc "schema" != some "stoicheia.registry/1" then throw (malformed a "unknown schema")
  let some cs := valField? doc "columns" >>= valList? | throw (malformed a "missing columns")
  let mut columns := #[]
  for c in cs do
    let some s := valStr? c | throw (malformed a "non-string column")
    if s.isEmpty || columns.contains s || s.toList.any Char.isWhitespace then throw (malformed a "empty/duplicate/invalid column")
    columns := columns.push s
  for key in #["id", "kind", "release", "status", "covers"] do
    if !columns.contains key then throw (malformed a s!"missing {key} column")
  let some controls := valField? doc "control" >>= valList? | throw (malformed a "missing controls")
  if controls.isEmpty then throw (inputEmpty a "empty registry")
  let mut lines := #[String.intercalate "\t" columns.toList]
  let mut ids := #[]
  for c in controls do
    let some fields := valDict? c | throw (malformed a "control not a table")
    for (k, _) in fields do if !columns.contains k then throw (malformed a s!"undeclared column {k}")
    let mut cells := #[]
    for col in columns do
      let some v := valField? c col | throw (malformed a s!"control omits {col}")
      let text ← if col == "covers" then do
        let some vs := valList? v | throw (malformed a "covers not a list")
        let mut ss := #[]
        for v in vs do
          let some s := valStr? v | throw (malformed a "covers not strings")
          if s.isEmpty || s.toList.any Char.isWhitespace || ss.contains s then throw (malformed a "invalid covers")
          ss := ss.push s
        pure (String.intercalate " " ss.toList)
      else do
        let some s := valStr? v | throw (malformed a s!"{col} not a string")
        if s.toList.any (fun c => c == '\n' || c == '\r' || c == '\t') then throw (malformed a "multiline field")
        pure s
      if col == "id" then
        if text.isEmpty || ids.contains text then throw (malformed a "empty/duplicate id")
        ids := ids.push text
      cells := cells.push text
    lines := lines.push (String.intercalate "\t" cells.toList)
  return String.intercalate "\n" lines.toList ++ "\n"

def canonicalRegistry (inp : CoreIn) : CheckM String := do
  let root ← fixtureChecker inp "p08"
  let text ← checkerText root "chain/REGISTRY.toml"
  let pin := trim (← checkerText root "chain/REGISTRY.sha256")
  require (hex pin && pin == sha text) "checker/chain/REGISTRY.sha256" "registry pin failure"
  let doc ← liftE ((parseTomlStr text).mapError (fun _ => malformed "checker/chain/REGISTRY.toml" "invalid TOML"))
  liftE (emitRegistryTsv doc)

def load (inp : CoreIn) : CheckM Coverage.Input := do
  let _ ← capture inp "p08" #["REGISTRY.tsv", "MARKS.tsv", "rulings.jsonl"]
  let registry ← packet inp "p08" "REGISTRY.tsv"
  let canonical ← canonicalRegistry inp
  if registry != canonical then throw (finding "registry_mismatch" "evidence/process/p08/REGISTRY.tsv" "RED registry registry-mismatch (packet differs from pinned checker projection)")
  let pol ← policy inp "p08" #["working_statuses", "item_kinds", "item_statuses", "item_releases", "marks"]
  let working ← policyList pol "working_statuses"
  let kinds ← policyList pol "item_kinds"
  let statuses ← policyList pol "item_statuses"
  let releases ← policyList pol "item_releases"
  let marks ← policyList pol "marks"
  let some ev := inp.evidence? | throw (inputMissing "--evidence" "missing --evidence")
  let dir := ev / "process/p08/ledger"
  let parts ← try dir.readDir catch _ => throw (inputMissing "evidence/process/p08/ledger" "missing ledger")
  let parts := (parts.filter (fun e => let n := e.fileName; n.startsWith "c" && n.length > 1 && (n.toList.drop 1).all Char.isDigit)).qsort (fun a b => a.fileName < b.fileName)
  if parts.isEmpty then throw (inputEmpty "evidence/process/p08/ledger" "no cN ledger parts")
  let mut input : Coverage.Input := {}
  for part in parts do
    let f := s!"ledger/{part.fileName}/ITEMS.jsonl"
    let a := s!"evidence/process/p08/{f}"
    let rs ← rows inp "p08" f
    for r in rs do
      let item ← nonempty a r "item"
      let kind ← nonempty a r "kind"
      let release ← nonempty a r "release"
      let status ← nonempty a r "status"
      require (kinds.contains kind && statuses.contains status && releases.contains release) a "invalid ledger enum"
      require (!input.items.any (·.item == item)) a "duplicate ledger item"
      input := { input with items := input.items.push ⟨item, kind, release, status⟩ }
  let rt ← table "evidence/process/p08/REGISTRY.tsv" registry #["id", "kind", "release", "covers", "status"]
  for r in rt.rows do
    let id := cell rt r "id"
    require (!id.isEmpty && !(cell rt r "kind").isEmpty && !(cell rt r "release").isEmpty) "evidence/process/p08/REGISTRY.tsv" "empty registry identity"
    let status := cell rt r "status"
    input := { input with controls := input.controls.push { id, covers := (split (cell rt r "covers") " ").toList, working := Coverage.workingStatus working.toList status } }
  let mt ← tsv inp "p08" "MARKS.tsv" #["item", "mark", "reason", "seen"] true
  for i in [:mt.rows.size] do
    let r := mt.rows[i]!
    let item := cell mt r "item"
    let mark := cell mt r "mark"
    require (!item.isEmpty && marks.contains mark) "evidence/process/p08/MARKS.tsv" "empty item or invalid mark"
    input := { input with marks := input.marks.push ⟨item, mark, cell mt r "reason", cell mt r "seen", s!"MARKS.tsv:{i+2}"⟩ }
  for r in ← rows inp "p08" "rulings.jsonl" do
    input := { input with rulings := input.rulings.insert (← nonempty "evidence/process/p08/rulings.jsonl" r "id") }
  return input

def report (inp : CoreIn) : CheckM Coverage.Report := do
  let input ← load inp
  return Coverage.check input (inp.release == "v1")
def core (inp : CoreIn) : IO CoreOut := outcome do
  let r ← report inp
  return r.bad.map (fun f => finding (f.why.replace "-" "_") f.item f.render)
def legacySummary (inp : CoreIn) (_out : CoreOut) : IO String := do
  match ← (report inp).run with | .ok r => return r.summary | .error _ => return "p08: 0 standing, 0 covered, 0 marked, 1 red; FAIL"
def legacyLines (inp : CoreIn) (out : CoreOut) : IO (Array String) := do
  match ← (report inp).run with
  | .error _ => return (out.findings.map (·.msg)).push (← legacySummary inp out)
  | .ok r => return r.notes ++ out.findings.map (·.msg) |>.push r.summary

/-! ## Adapter -/
def control : Control := {
  id := "P08", family := "process", scope := "global", control := "Every standing ledger requirement covered or acknowledged"
  redWhen := "unmapped standing item", upstream := "ledger", release := "all"
  edges := #[{ id := "ledger_coverage", fromPats := #["process", "checker", "policy", "evaluation"], toPat := "process-ok", check := "ledger_coverage", status := .built, order := 1450 }]
  routes := #[{ check := "ledger_coverage", clean := "testdata/chain/P08/clean", plant := "testdata/chain/P08/plant-unmapped_standing", target := "process-ok", key := "unmapped_standing:R901.2" }]
  plants := #[
    { check := "ledger_coverage", fixture := "testdata/chain/P08/plant-absent-cover", target := "process-ok", key := "unmapped_standing:R901.1" },
    { check := "ledger_coverage", fixture := "testdata/chain/P08/plant-dangling_cover", target := "process-ok", key := "dangling_cover:R999.1" },
    { check := "ledger_coverage", fixture := "testdata/chain/P08/plant-empty_mark_reason", target := "process-ok", key := "empty_mark_reason:R901.2" },
    { check := "ledger_coverage", fixture := "testdata/chain/P08/plant-evidence_absent", target := "process-ok", key := "input_missing:--evidence" },
    { check := "ledger_coverage", fixture := "testdata/chain/P08/plant-input_empty", target := "process-ok", key := "input_empty:evidence/process/p08/ledger/c1/ITEMS.jsonl" },
    { check := "ledger_coverage", fixture := "testdata/chain/P08/plant-input_malformed", target := "process-ok", key := "input_malformed:evidence/process/p08/ledger/c1/ITEMS.jsonl" },
    { check := "ledger_coverage", fixture := "testdata/chain/P08/plant-input_missing", target := "process-ok", key := "input_missing:evidence/process/p08/ledger/c1/ITEMS.jsonl" },
    { check := "ledger_coverage", fixture := "testdata/chain/P08/plant-input_unreadable", target := "process-ok", key := "input_unreadable:evidence/process/p08/ledger/c1/ITEMS.jsonl" },
    { check := "ledger_coverage", fixture := "testdata/chain/P08/plant-policy_missing", target := "process-ok", key := "input_missing:policy/PROCESS.toml" },
    { check := "ledger_coverage", fixture := "testdata/chain/P08/plant-registry_mismatch", target := "process-ok", key := "registry_mismatch:evidence/process/p08/REGISTRY.tsv" },
    { check := "ledger_coverage", fixture := "testdata/chain/P08/plant-registry_pin", target := "process-ok", key := "input_malformed:checker/chain/REGISTRY.sha256" },
    { check := "ledger_coverage", fixture := "testdata/chain/P08/plant-reordered", target := "process-ok", key := "unmapped_standing:R901.2" },
    { check := "ledger_coverage", fixture := "testdata/chain/P08/plant-unknown_seen", target := "process-ok", key := "unknown_seen:R901.2" }
  ]
  inputs := #["--evidence:process/p08", "--policy:PROCESS.toml", "--release", "checker:chain/REGISTRY.toml", "checker:chain/REGISTRY.sha256"]
  causes := #["registry_mismatch", "dangling_cover", "empty_mark_reason", "unknown_seen", "unmapped_standing"]
  cores := #[("ledger_coverage", .global core)]
  legacySummary? := some legacySummary }
end V1.Controls.P08
