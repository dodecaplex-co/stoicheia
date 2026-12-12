import V1.Controls.P01
import V1.Carry
namespace V1.Controls.P05
open V1 V1.Chain V1.Controls Process Lean
private def finding := Process.findingFor "P05"

structure ReviewRow where
  path : String
  sha256 : String
  date : String
  review : String
  verdict : String
  reviewer : String
  deriving Inhabited, BEq

def identity (s : String) : Bool :=
  let parts := s.splitOn "/"
  (Base.Regex.fullmatch (Base.Regex.const "[a-z][a-z0-9_-]*/[a-z0-9][a-z0-9._-]*") (Base.str s)).isSome &&
    parts.all (fun p => p != "unknown" && p != "unresolved")

def reviewFindings (listed : Array (String × Option String)) (reviewed : Array ReviewRow)
    (checker : Array (String × String × String)) : Array Finding := Id.run do
  let mut fs := #[]
  let counts := fun (r : ReviewRow) => r.verdict == "PASS" || r.verdict == "FIXED"
  for (p, h) in listed do
    if p.startsWith "lines/" then continue
    match h with
    | none => fs := fs.push (finding "listed_missing" p s!"  UNREVIEWED {p} (MISSING)")
    | some h =>
      if !reviewed.any (fun r => r.path == p && r.sha256 == h && counts r) then
        fs := fs.push (finding "unreviewed" p s!"  UNREVIEWED {p} ({takeStr h 12})")
  for (p, h, author) in checker do
    let full := "v1/" ++ p
    let good := reviewed.filter (fun r => r.path == full && r.sha256 == h && counts r)
    if !identity author then fs := fs.push (finding "author_unrecorded" full s!"  AUTHOR UNRECORDED {full}")
    if good.isEmpty then fs := fs.push (finding "unreviewed" full s!"  UNREVIEWED {full} ({takeStr h 12})")
    else if !good.any (fun r => identity r.reviewer) then
      fs := fs.push (finding "reviewer_unrecorded" full s!"  REVIEWER UNRECORDED {full}")
    else if identity author && !good.any (fun r => identity r.reviewer && r.reviewer != author) then
      fs := fs.push (finding "review_not_independent" full s!"  SELF REVIEW {full} ({author})")
  return fs

/-- `REVIEWED.tsv` as `review_gate.py` reads it (`reviewed()`): today's five columns `path sha256 date review verdict`,
    or six with `reviewer` (part 3: "empty on old rows", so a five-field row under the six-column header has an empty
    reviewer). A row repeating the header (the five names, or exactly the file's header) is the script's non-counting
    row (its verdict is `verdict`) and is skipped; today's table holds two. Every other row, including a header-like
    row with extra cells, is checked as before. (Review W11, hole 1; S5 wave 2, P05 hole 2.) -/
def parseReviewed (a txt : String) : Except Finding (Array ReviewRow) := do
  let five := #["path", "sha256", "date", "review", "verdict"]
  let cellsOf := fun (l : String) => ((l.replace "\r" "").splitOn "\t").toArray
  let ls := txt.splitOn "\n"
  let ls := if ls.getLast! == "" then ls.dropLast else ls
  let header := cellsOf (ls.headD "")
  unless header == five || header == five.push "reviewer" do
    throw (malformed a "expected header path, sha256, date, review, verdict[, reviewer]")
  let mut out := #[]
  for l in ls.drop 1 do
    let c := cellsOf l
    if c == five || c == header then continue
    unless c.size == header.size || c.size == 5 do throw (malformed a "wrong field count")
    let row : ReviewRow := ⟨c[0]!, c[1]!, c[2]!, c[3]!, c[4]!, c[5]?.getD ""⟩
    unless safeRel row.path && hex row.sha256 && !row.date.isEmpty && !row.review.isEmpty do
      throw (malformed a "invalid review row")
    out := out.push row
  return out

structure State where
  listed : Array (String × Option String)
  reviewed : Array ReviewRow
  checker : Array (String × String × String)
  /-- R765.7 (carry-x23): the control files carried past the tag, with their reason: not judged, listed by name. -/
  carried : Array (String × String) := #[]
  deriving Inhabited

/-- R765.7 (carry-x23, `V1/Carry.lean`): a `chain/CONTROLS.toml` row carries its control past the tag only when its exact
    `id` is uniquely listed on `es` (`V1/CarryList.lean`) with `R765.7` and a reason of record, and the TOML row holds
    release `after-tag`, `carried_by = "R765.7"` and that exact `carry_reason`. Anything else is judged as every other. -/
def carriedRowWith? (es : Array V1.Carry.Entry) (row : Option Base.Value) : Option String := do
  let c ← row
  let id ← valFieldStr? c "id"
  guard ((valFieldStr? c "release") == some V1.Carry.carryRelease)
  guard ((valFieldStr? c "carried_by") == some V1.Carry.carryRuling)
  let why ← valFieldStr? c "carry_reason"
  let e ← V1.Carry.validEntry? es id
  guard (e.reason == why)
  return why

def carriedRow? (row : Option Base.Value) : Option String :=
  carriedRowWith? V1.Carry.entries row

def load (inp : CoreIn) : CheckM State := do
  let _ ← capture inp "p05" #["CONTROLS.txt", "REVIEWED.tsv", "HASHES.tsv"]
  let txt ← packet inp "p05" "CONTROLS.txt"
  let paths := ((txt.splitOn "\n").filter (fun l => !(trim l).isEmpty && !l.startsWith "#")).map trim |>.toArray
  if paths.isEmpty then throw (inputEmpty "evidence/process/p05/CONTROLS.txt" "empty control list")
  let hashes ← tsv inp "p05" "HASHES.tsv" #["path", "sha256"] true
  let mut seen := #[]
  for row in hashes.rows do
    let path := cell hashes row "path"
    let h := cell hashes row "sha256"
    require (safeRel path && !path.startsWith "lines/" && !seen.contains path && (h == "MISSING" || hex h)) "evidence/process/p05/HASHES.tsv" "invalid/duplicate hash observation"
    seen := seen.push path
  let mut listed := #[]
  for path in paths do
    require (safeRel path) "evidence/process/p05/CONTROLS.txt" "noncanonical control path"
    if path.startsWith "lines/" then listed := listed.push (path, none); continue
    let some row := hashes.rows.find? (cell hashes · "path" == path) | throw (inputMissing "evidence/process/p05/HASHES.tsv" s!"missing hash observation for {path}")
    let h := cell hashes row "sha256"
    listed := listed.push (path, if h == "MISSING" then none else some h)
  let reviewed ← liftE (parseReviewed "evidence/process/p05/REVIEWED.tsv" (← packet inp "p05" "REVIEWED.tsv"))
  let root ← fixtureChecker inp "p05"
  -- S5 wave 2, P05 hole 1: `checkerText` (`Process.readOutside`) refuses a symlink anywhere above its root, while a
  -- root alias (`/tmp`, a linked evidence root or install) is accepted by the resolver; read from the real path.
  -- Below the root every symlink is still refused.
  let root ← ExceptT.mk (do
    try return .ok (← IO.FS.realPath root)
    catch e =>
      match e with
      | .noFileOrDirectory .. => return .error (inputMissing "checker/V1/Controls/All.lean" "missing checker/V1/Controls/All.lean")
      | _ => return .error (inputUnreadable "checker/V1/Controls/All.lean" "checker root unreadable"))
  let all ← checkerText root "V1/Controls/All.lean"
  let reg ← liftE ((parseTomlStr (← checkerText root "chain/CONTROLS.toml")).mapError (fun _ => malformed "checker/chain/CONTROLS.toml" "invalid TOML"))
  let some controls := valField? reg "control" >>= valList? | throw (malformed "checker/chain/CONTROLS.toml" "missing control registry")
  if controls.isEmpty then throw (inputEmpty "checker/chain/CONTROLS.toml" "empty installed control registry")
  -- S5 wave 2, P05 hole 3: ids are unique as the file names they bind (`A-53` and `A53` are one control).
  let mut controlIds := #[]
  for c in controls do
    let some id := valFieldStr? c "id" | throw (malformed "checker/chain/CONTROLS.toml" "control id required")
    let norm := id.replace "-" ""
    require (!norm.isEmpty && !controlIds.contains norm) "checker/chain/CONTROLS.toml" "empty or duplicate control id"
    controlIds := controlIds.push norm
  -- S5 wave 2, P05 hole 4: every `V1.Controls.<Name>` an `import` line names counts, however it is spaced, and a line
  -- may import several modules; text after `--` is a comment.
  let mut checker := #[]
  let mut carried := #[]
  let mut names : Array String := #[]
  for line in all.splitOn "\n" do
    let code := (line.splitOn "--").headD ""
    let words := (((code.replace "\t" " ").replace "\r" " ").splitOn " ").filter (!·.isEmpty) |>.toArray
    if !(words.extract 0 3).contains "import" then continue
    for word in words do
      if !word.startsWith "V1.Controls." then continue
      let name := String.ofList (word.toList.drop "V1.Controls.".length)
      if #["Core", "Adapt", "Registry", "Cli", "All"].contains name || names.contains name then continue
      require (!name.isEmpty && name.toList.all Char.isAlphanum) "checker/V1/Controls/All.lean" "unexpected import"
      names := names.push name
      let p := s!"V1/Controls/{name}.lean"
      let txt ← checkerText root p
      let row := controls.find? (fun c => (valFieldStr? c "id").any (fun id => id.replace "-" "" == name))
      let author := row.bind (valFieldStr? · "author") |>.getD ""
      match carriedRow? row with
      | some why => carried := carried.push (p, why)
      | none => checker := checker.push (p, sha txt, author)
  if checker.isEmpty && carried.isEmpty then throw (inputEmpty "checker/V1/Controls/All.lean" "no installed controls")
  return { listed, reviewed, checker, carried }

def core (inp : CoreIn) : IO CoreOut := outcome do
  let s ← load inp
  return reviewFindings s.listed s.reviewed s.checker

def legacySummary (inp : CoreIn) (_out : CoreOut) : IO String := do
  match ← (load inp).run with
  | .error _ => return "review_gate: FAIL input error"
  | .ok s =>
    let u := reviewFindings s.listed s.reviewed #[] |>.size
    return s!"review_gate: {s.listed.size-u} of {s.listed.size} controls reviewed on their current bytes; {u} UNREVIEWED"
def legacyLines (inp : CoreIn) (_out : CoreOut) : IO (Array String) := do
  match ← (load inp).run with
  | .error f => return #[f.msg, "review_gate: FAIL input error"]
  | .ok s =>
    let carried := s.carried.map fun (p, why) => s!"  CARRIED v1/{p} ({V1.Carry.carryRuling}): {why}"
    return ((reviewFindings s.listed s.reviewed #[]).map (·.msg) ++ carried).push (← legacySummary inp {})

/-! ## Adapter -/
def control : Control := {
  id := "P05", family := "process", scope := "global", control := "Current control bytes independently reviewed"
  redWhen := "unreviewed or self-reviewed", upstream := "-", release := "all"
  edges := #[{ id := "review_gate", fromPats := #["process", "policy", "checker"], toPat := "process-ok", check := "review_gate", status := .built, order := 1440 }]
  routes := #[{ check := "review_gate", clean := "testdata/chain/P05/clean", plant := "testdata/chain/P05/plant-unreviewed", target := "process-ok", key := "unreviewed:scripts/zedd.sh" }]
  plants := #[
    { check := "review_gate", fixture := "testdata/chain/P05/plant-registry_duplicate", target := "process-ok", key := "input_malformed:checker/chain/CONTROLS.toml" },
    { check := "review_gate", fixture := "testdata/chain/P05/plant-author_unrecorded", target := "process-ok", key := "author_unrecorded:v1/V1/Controls/Zedd.lean" },
    { check := "review_gate", fixture := "testdata/chain/P05/plant-evidence_absent", target := "process-ok", key := "input_missing:--evidence" },
    { check := "review_gate", fixture := "testdata/chain/P05/plant-input_empty", target := "process-ok", key := "input_empty:evidence/process/p05/HASHES.tsv" },
    { check := "review_gate", fixture := "testdata/chain/P05/plant-input_malformed", target := "process-ok", key := "input_malformed:evidence/process/p05/HASHES.tsv" },
    { check := "review_gate", fixture := "testdata/chain/P05/plant-input_missing", target := "process-ok", key := "input_missing:evidence/process/p05/HASHES.tsv" },
    { check := "review_gate", fixture := "testdata/chain/P05/plant-input_unreadable", target := "process-ok", key := "input_unreadable:evidence/process/p05/HASHES.tsv" },
    { check := "review_gate", fixture := "testdata/chain/P05/plant-listed_missing", target := "process-ok", key := "listed_missing:scripts/zedd.sh" },
    { check := "review_gate", fixture := "testdata/chain/P05/plant-reordered", target := "process-ok", key := "unreviewed:scripts/zedd.sh" },
    { check := "review_gate", fixture := "testdata/chain/P05/plant-review_not_independent", target := "process-ok", key := "review_not_independent:v1/V1/Controls/Zedd.lean" },
    { check := "review_gate", fixture := "testdata/chain/P05/plant-reviewer_unrecorded", target := "process-ok", key := "reviewer_unrecorded:v1/V1/Controls/Zedd.lean" },
    { check := "review_gate", fixture := "testdata/chain/P05/plant-verdict", target := "process-ok", key := "unreviewed:scripts/zedd.sh" }
  ]
  inputs := #["--evidence:process/p05", "checker:V1/Controls/*.lean", "checker:chain/CONTROLS.toml"]
  causes := #["listed_missing", "unreviewed", "author_unrecorded", "reviewer_unrecorded", "review_not_independent"]
  cores := #[("review_gate", .global core)]
  folds := #["C-22"]
  legacySummary? := some legacySummary }
end V1.Controls.P05
