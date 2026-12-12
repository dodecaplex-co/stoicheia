import V1.Controls.P01
namespace V1.Controls.P04
open V1 V1.Chain V1.Controls Process Lean
private def finding := Process.findingFor "P04"

abbrev Regex := Base.Regex.Pattern
def askMatches (pattern : Regex) (words : String) : Bool := (Base.Regex.search pattern (Base.str words)).isSome

def normalizedAt (stamp : String) : String :=
  let n := stamp.length
  if n >= 5 && (stamp.toList[n-5]! == '+' || stamp.toList[n-5]! == '-') &&
      (stamp.toList.drop (n-4)).all Char.isDigit then
    takeStr stamp (n-2) ++ ":" ++ String.ofList (stamp.toList.drop (n-2))
  else stamp

def messageKey (r : Json) : String := normalizedAt (js r "at") ++ "|" ++ sha (js r "words")

/-- A guard path the observation table can answer: `work:`, `scratch:` or `main:` and one canonical relative path.
    Anything else is a broken guard (`guard_missing`), judged per row, never a missing observation (S5 wave 2, P04
    hole 1). -/
def validGuardPath (gp : String) : Bool :=
  let parts := gp.splitOn ":"
  parts.length == 2 && #["work", "scratch", "main"].contains (parts.headD "") && safeRel (parts.getLast!)

structure State where
  index : Array Json
  words : Array Json
  guards : Table
  statuses : Array String
  pattern : Regex
  deriving Inhabited

def load (inp : CoreIn) : CheckM State := do
  let _ ← capture inp "p04" #["FIVE-WHYS-ALL.jsonl", "WORDS.jsonl", "GUARD-PATHS.tsv", "main.sha"]
  let index ← rows inp "p04" "FIVE-WHYS-ALL.jsonl"
  for r in index do
    -- S5 wave 2, P04 hole 2: a row's id is its identity in every key, so it must be nonempty.
    let _ ← nonempty "evidence/process/p04/FIVE-WHYS-ALL.jsonl" r "id"
    for k in #["status", "guard_path", "on_private_main"] do let _ ← field "evidence/process/p04/FIVE-WHYS-ALL.jsonl" r k
    let ks ← liftE ((r.getObjValAs? (Array Json) "ask_keys").mapError (fun _ => malformed "evidence/process/p04/FIVE-WHYS-ALL.jsonl" "ask_keys array required"))
    for k in ks do
      let _ ← field "evidence/process/p04/FIVE-WHYS-ALL.jsonl" k "at"
      let h ← field "evidence/process/p04/FIVE-WHYS-ALL.jsonl" k "words_hash"
      require (hex h) "evidence/process/p04/FIVE-WHYS-ALL.jsonl" "invalid ask hash"
  let words ← rows inp "p04" "WORDS.jsonl"
  for r in words do
    let _ ← nonempty "evidence/process/p04/WORDS.jsonl" r "at"
    let _ ← field "evidence/process/p04/WORDS.jsonl" r "words"
    let _ ← liftE ((r.getObjValAs? Bool "pasted").mapError (fun _ => malformed "evidence/process/p04/WORDS.jsonl" "pasted must be boolean"))
  let guards ← tsv inp "p04" "GUARD-PATHS.tsv" #["guard_path", "exists", "on_main"] true
  let mut seen := #[]
  for r in guards.rows do
    let gp := cell guards r "guard_path"
    require (!gp.isEmpty && !seen.contains gp && #["yes", "no"].contains (cell guards r "exists") && #["yes", "no"].contains (cell guards r "on_main")) "evidence/process/p04/GUARD-PATHS.tsv" "invalid/duplicate observation"
    seen := seen.push gp
  for r in index do
    let gp := trim (js r "guard_path")
    if validGuardPath gp then
      require (seen.contains gp) "evidence/process/p04/GUARD-PATHS.tsv" s!"missing observation for {gp}"
  require (hex (trim (← packet inp "p04" "main.sha")) 40) "evidence/process/p04/main.sha" "expected 40 hex"
  let pol ← policy inp "p04" #["statuses", "ask_pattern"]
  let statuses ← policyList pol "statuses"
  let some pat := valFieldStr? pol "ask_pattern" | throw (malformed "policy/PROCESS.toml" "ask_pattern string required")
  -- Verify.Regex cannot express Python \s/\b or re.I. Base.Regex is the staged Python-compatible engine.
  let pattern ← liftE ((Base.Regex.compile (Base.str ("(?i)" ++ pat))).mapError (fun _ => malformed "policy/PROCESS.toml" "invalid ask_pattern"))
  return { index, words, guards, statuses, pattern }

def judge (s : State) : Array Finding := Id.run do
  let mut fs := #[]
  let mut seen := #[]
  let mut keys := #[]
  for r in s.index do
    let id := js r "id"
    let add := fun c m => finding c id s!"FAIL {id}: {m}"
    if seen.contains id then fs := fs.push (add "duplicate_id" "duplicate id")
    seen := seen.push id
    let st := js r "status"
    if !s.statuses.contains st then fs := fs.push (add "bad_status" s!"status {pyRepr st} is not one of {String.intercalate ", " s.statuses.toList}")
    let gp := trim (js r "guard_path")
    let obs := s.guards.rows.find? (cell s.guards · "guard_path" == gp)
    let parts := gp.splitOn ":"
    let valid := validGuardPath gp
    if st == "guarded-in-code" then
      if gp.isEmpty then fs := fs.push (add "guard_missing" "guarded-in-code names no guard path")
      else if !valid || obs.all (cell s.guards · "exists" != "yes") then fs := fs.push (add "guard_missing" s!"guard path {gp} does not exist")
    if valid then
      let want := obs.map (cell s.guards · "on_main") |>.getD "no"
      let says := js r "on_private_main"
      if says != want then fs := fs.push (add "main_disagrees" s!"on_private_main says {pyRepr says}, private main says {pyRepr want} for {parts.getLast!}")
    for k in ja r "ask_keys" do keys := keys.push (js k "at" ++ "|" ++ js k "words_hash")
  for i in [:s.words.size] do
    let w := s.words[i]!
    if jb w "pasted" || !askMatches s.pattern (js w "words") then continue
    let k := messageKey w
    if !keys.contains k then
      let words := pyRepr (takeStr (js w "words") 90)
      fs := fs.push ⟨mkKey "ask_unrowed" [hashAnchor k], s!"FAIL WORDS line {i+1}: owner ask with no row: key {k} words {words}"⟩
  return fs

def summary (s : State) : String :=
  let n := fun st => (s.index.filter (js · "status" == st)).size
  s!"five-whys: {s.index.size} rows, {n "guarded-in-code"} guarded in code, {n "prose-only"} prose only, {n "no-guard"} no guard, {n "not-done"} not done"
def core (inp : CoreIn) : IO CoreOut := outcome do return judge (← load inp)
def legacySummary (inp : CoreIn) (_out : CoreOut) : IO String := do
  match ← (load inp).run with | .ok s => return summary s | .error _ => return "five-whys: FAIL input error"
def legacyLines (inp : CoreIn) (out : CoreOut) : IO (Array String) := do
  return out.findings.map (·.msg) |>.push (← legacySummary inp out)

/-! ## Adapter -/
def control : Control := {
  id := "P04", family := "process", scope := "global", control := "Every five-whys ask has a row and each claimed guard exists"
  redWhen := "unrowed ask or broken guard", upstream := "-", release := "all"
  edges := #[{ id := "fivewhys_guards", fromPats := #["process", "policy"], toPat := "process-ok", check := "fivewhys_guards", status := .built, order := 1430 }]
  routes := #[{ check := "fivewhys_guards", clean := "testdata/chain/P04/clean", plant := "testdata/chain/P04/plant-guard_missing", target := "process-ok", key := "guard_missing:W901" }]
  plants := #[
    { check := "fivewhys_guards", fixture := "testdata/chain/P04/plant-ask_unrowed-reordered", target := "process-ok", key := "ask_unrowed:h05e1e5dd5c2c" },
    { check := "fivewhys_guards", fixture := "testdata/chain/P04/plant-ask_unrowed", target := "process-ok", key := "ask_unrowed:h05e1e5dd5c2c" },
    { check := "fivewhys_guards", fixture := "testdata/chain/P04/plant-bad_status", target := "process-ok", key := "bad_status:W902" },
    { check := "fivewhys_guards", fixture := "testdata/chain/P04/plant-duplicate_id", target := "process-ok", key := "duplicate_id:W901" },
    { check := "fivewhys_guards", fixture := "testdata/chain/P04/plant-evidence_absent", target := "process-ok", key := "input_missing:--evidence" },
    { check := "fivewhys_guards", fixture := "testdata/chain/P04/plant-input_empty", target := "process-ok", key := "input_empty:evidence/process/p04/GUARD-PATHS.tsv" },
    { check := "fivewhys_guards", fixture := "testdata/chain/P04/plant-input_malformed", target := "process-ok", key := "input_malformed:evidence/process/p04/GUARD-PATHS.tsv" },
    { check := "fivewhys_guards", fixture := "testdata/chain/P04/plant-input_missing", target := "process-ok", key := "input_missing:evidence/process/p04/GUARD-PATHS.tsv" },
    { check := "fivewhys_guards", fixture := "testdata/chain/P04/plant-input_unreadable", target := "process-ok", key := "input_unreadable:evidence/process/p04/GUARD-PATHS.tsv" },
    { check := "fivewhys_guards", fixture := "testdata/chain/P04/plant-main_disagrees", target := "process-ok", key := "main_disagrees:W901" },
    { check := "fivewhys_guards", fixture := "testdata/chain/P04/plant-policy_missing", target := "process-ok", key := "input_missing:policy/PROCESS.toml" },
    { check := "fivewhys_guards", fixture := "testdata/chain/P04/plant-reordered", target := "process-ok", key := "guard_missing:W901" }
  ]
  inputs := #["--evidence:process/p04", "--policy:PROCESS.toml"]
  causes := #["duplicate_id", "bad_status", "guard_missing", "main_disagrees", "ask_unrowed"]
  cores := #[("fivewhys_guards", .global core)]
  folds := #["B-112"]
  legacySummary? := some legacySummary }
end V1.Controls.P04
