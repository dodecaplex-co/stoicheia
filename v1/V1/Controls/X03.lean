import V1.Controls.Core
import V1.Controls.Shared.BuildInputs
import V1.Controls.Adapt
import V1.Controls.Shared.TreeInputs
import Fidelity.Scan
-- render begin
import V1.Controls.Shared.Views
-- render end

namespace V1.Controls.X03
open V1 V1.Chain V1.Controls
-- render begin
open Shared.Views
-- render end

private def fail (key msg : String) : CoreOut := .ofFindings #[{key, msg}]

private def slug (s : String) : String :=
  String.ofList ((s.toLower.toList.filter fun c => c.isAlphanum || c == ' ' || c == '-').map fun c => if c == ' ' then '-' else c)

/-- Heading identities use GitHub's duplicate suffix, never a line or offset. -/
def sections (md : String) (page : Bool := false) : Array (String × String) := Id.run do
  let mut out : Array (String × String) := #[]
  let mut key := if page then "head" else "preamble"
  let mut body := ""
  let mut seen : Std.HashMap String Nat := {}
  let mut fenced := false
  let ls := (md.splitOn "\n").toArray
  for i in [:ls.size] do
    let line := ls[i]!
    if (trimStr line).startsWith "```" || (trimStr line).startsWith "~~~" then fenced := !fenced
    let heading := !fenced && (if page then line.startsWith "## " else line.startsWith "#")
    if heading then
      out := out.push (key, body)
      let base := slug (trimStr (String.ofList (line.toList.dropWhile (· == '#'))))
      let n := seen.getD base 0
      key := base ++ (if n == 0 then "" else s!"-{n}")
      seen := seen.insert base (n + 1)
      body := ""
    body := body ++ line ++ (if i + 1 < ls.size then "\n" else "")
  return out.push (key, body)

private def firstDifference (a b : String) : String := Id.run do
  let xs := (a.splitOn "\n").toArray
  let ys := (b.splitOn "\n").toArray
  for i in [:max xs.size ys.size] do
    if xs[i]? != ys[i]? then
      return s!"section line {i+1}: generated {clipStr (xs[i]?.getD "<absent>") 100}; committed {clipStr (ys[i]?.getD "<absent>") 100}"
  return "byte difference"

private def sectionDiffs (expected actual path : String) (page : Bool) : Array Finding := Id.run do
  let a := sections expected page
  let b := sections actual page
  let mut fs := #[]
  for (k,t) in a do
    match b.find? (·.1 == k) with
    | none => fs := fs.push {key := "missing_section:" ++ path ++ "#" ++ k, msg := "generated section absent"}
    | some (_,s) =>
      if t != s then fs := fs.push {key := "differs:" ++ path ++ "#" ++ k, msg := firstDifference t s}
  for (k,_) in b do
    if !a.any (·.1 == k) then fs := fs.push {key := "extra_section:" ++ path ++ "#" ++ k, msg := "unexpected committed section"}
  return fs

/-- A row reference or section slug as one key anchor: itself when it has an anchor form, else `hashAnchor` of it
    (a numeric reference such as `42`, or `I.47 sq`), before the key is joined (ADAPT E-d). -/
private def refAnchor (r : String) : String := if r.contains ':' || (anchorForm? r).isNone then hashAnchor r else r

/-- First-column reference, independent of physical table position. -/
def mdRowsByRef (md : String) : Array (String × String) := Id.run do
  let mut out := #[]
  for ln in md.splitOn "\n" do
    let t := trimStr ln
    if !t.startsWith "|" then continue
    let cols := (t.splitOn "|").toArray.map trimStr
    let some col := cols.find? (fun c => c.startsWith "[" || c.startsWith "`") | continue
    let key := (if col.startsWith "[" then ((col.drop 1).toString.splitOn "](").headD col else col).replace "`" ""
    out := out.push (key,ln)
  return out

def compare (expected actual : String) : Array Finding := Id.run do
  if expected == actual then return #[]
  let a := mdRowsByRef expected
  let b := mdRowsByRef actual
  let mut fs : Array Finding := #[]
  for (key,row) in a do
    match b.find? (·.1 == key) with
    | none => fs := fs.push {key := mkKey "row_missing" [refAnchor key], msg := key ++ ": " ++ "generated row absent"}
    | some (_,s) => if s != row then fs := fs.push {key := mkKey "row_differs" [refAnchor key], msg := key ++ ": " ++ firstDifference row s}
  for (key,_) in b do
    if !a.any (·.1 == key) then fs := fs.push {key := mkKey "row_extra" [refAnchor key], msg := key ++ ": " ++ "unexpected committed row"}
  let withoutRows := fun s : String => String.intercalate "\n" ((s.splitOn "\n").filter fun ln => !(trimStr ln).startsWith "|")
  let aSec := sections (withoutRows expected)
  let bSec := sections (withoutRows actual)
  -- I0 04h (group-1 VM: `compared CERTIFICATE.md: prefix needs an own-cause finding naming the file`): a section key
  -- names the view it compares, as X04 and E13 do (FROZEN-FIRST 7.9); row keys keep their references.
  for (key,body) in aSec do
    if (bSec.find? (·.1 == key)).map (·.2) != some body then
      fs := fs.push {key := mkKey "section_differs" ["CERTIFICATE.md", refAnchor key], msg := key ++ ": " ++ "certificate prose differs"}
  for (key,_) in bSec do
    if !aSec.any (·.1 == key) then fs := fs.push {key := mkKey "section_differs" ["CERTIFICATE.md", refAnchor key], msg := key ++ ": " ++ "unexpected certificate section"}
  if fs.isEmpty then fs := fs.push {key := "bytes_differ", msg := "certificate bytes differ"}
  return fs

private def freshFacts (inp : CoreIn) (work : System.FilePath) : IO (Except CoreOut System.FilePath) := do
  if let .error f ← Shared.validateBuildInputs inp.tree then return .error (.ofFindings #[f])
  let toolchain ← match ← checked inp.tree "lean-toolchain" with
    | .ok t => pure t | .error f => return .error (.ofFindings #[f])
  -- render begin
  if trimStr toolchain != "leanprover/lean4:v" ++ Lean.versionString then
  -- render end
    return .error (fail "input_malformed:lean-toolchain" "unsupported toolchain; no toolchain download is permitted")
  let lakeTxt ← match ← checked inp.tree "lakefile.toml" with
    | .ok t => pure t | .error f => return .error (.ofFindings #[f])
  let lakeDoc ← match parseTomlStr lakeTxt with
    | .ok d => pure d | .error _ => return .error (fail "input_malformed:lakefile.toml" "malformed package configuration")
  if (valField? lakeDoc "require").isSome || (valFieldStr? lakeDoc "srcDir").any (· != ".") then
    return .error (fail "input_malformed:lakefile.toml" "external package dependencies or source roots are not permitted")
  if let some libs := valField? lakeDoc "lean_lib" >>= valList? then
    if libs.any (fun lib => (valFieldStr? lib "srcDir").any (· != ".")) then
      return .error (fail "input_malformed:lakefile.toml" "external source roots are not permitted")
  if ← isRegularFile (inp.tree / "lake-manifest.json") then
    let txt ← match ← checked inp.tree "lake-manifest.json" with
      | .ok t => pure t | .error f => return .error (.ofFindings #[f])
    let manifest ← match parseJsonStr txt with
      | .ok d => pure d | .error _ => return .error (fail "input_malformed:lake-manifest.json" "invalid package manifest")
    let some packages := valField? manifest "packages" >>= valList?
      | return .error (fail "input_malformed:lake-manifest.json" "missing package inventory")
    if !packages.isEmpty then return .error (fail "input_malformed:lake-manifest.json" "external packages are not permitted")
  -- render begin
  let files ← walkRegularFiles inp.tree [".git", ".lake", ".v1-work", ".v1-inputs", ".control-work", ".test-work", "v1"]
  -- render end
  let rels := files.filter fun f => f.endsWith ".lean" || #["lean-toolchain", "lakefile.toml", "lake-manifest.json"].contains f
  if !rels.contains "Certificate/Facts.lean" then return .error (fail "input_missing:Certificate/Facts.lean" "fresh facts generator absent")
  let key := Base.Sha256.digest (← snapshot inp.tree (rels.filter (· != "Certificate/Facts.lean"))).toUTF8
  -- render begin
  let source := (← freshBuildRoot inp.tree) / "facts" / key
  -- render end
  IO.FS.createDirAll source
  for rel in rels do
    let same ← if ← isRegularFile (source / rel) then
      pure ((← IO.FS.readBinFile (source / rel)) == (← IO.FS.readBinFile (inp.tree / rel))) else pure false
    if !same then copyFileBytes (inp.tree / rel) (source / rel)
  let targets ← match ← discoverShippedTargets source with
    | .ok ts => pure ts
    | .error _ => return .error (fail "input_malformed:lakefile.toml" "cannot discover shipped Lean modules")
  let limit ← resolveStepTimeoutMs "facts" inp.timeoutMs? inp.stepTimeouts
  let lake ← resolveTool "lake"
  let env := (← cleanToolEnv) ++ #[("LEAN_ABORT_ON_PANIC", some "1")]
  let b ← runProcTimed lake (#["build"] ++ targets.buildModules) (some source) env (some limit)
  if b.timedOut then return .error (.ofTimeout "facts" "fresh facts build timed out")
  if b.exitCode != 0 then return .error (fail "facts_unavailable" "fresh facts build failed")
  removePathRec (source / "facts.json")
  let r ← runProcTimed lake #["env", "lean", "Certificate/Facts.lean"] (some source) env (some limit)
  if r.timedOut then return .error (.ofTimeout "facts" "fresh facts emission timed out")
  if r.exitCode != 0 then return .error (fail "facts_unavailable" "fresh facts emission failed")
  let txt ← match ← checked source "facts.json" with
    | .ok t => pure t
    | .error f => return .error (.ofFindings #[f])
  if !(parseJsonStr txt).isOk then return .error (fail "input_malformed:facts.json" "fresh facts malformed")
  let tree := work / "tree"
  removePathRec tree
  IO.FS.createDirAll tree
  let renderInputs ← match ← declaredViewInputs inp "X03" 0 with
    | .ok rs => pure rs | .error f => return .error (.ofFindings #[f])
  for rel in renderInputs do
    if ← isPathDir (inp.tree / rel) then IO.FS.createDirAll (tree / rel)
    else if ← isRegularFile (inp.tree / rel) then copyFileBytes (inp.tree / rel) (tree / rel)
  IO.FS.writeFile (tree / "facts.json") txt
  return .ok tree

private def runCore (inp : CoreIn) : IO CoreOut := do
  try
    let treeBefore ← match ← viewState inp "X03" 0 with
      | .ok h => pure h | .error f => return .ofFindings #[f]
    if let .error f ← releaseScope inp then return .ofFindings #[f]
    let actual ← match ← checked inp.tree "CERTIFICATE.md" with
      | .ok s => pure s | .error f => return .ofFindings #[f]
    -- render begin
    if let .error e ← sharedInput inp then return e
    let work := (← freshBuildRoot inp.tree) / "view"
    -- render end
    let tree ← match ← freshFacts inp work with
      | .ok t => pure t | .error e => return e
    -- render begin
    match ← render inp "X03" 0 tree with
    -- render end
    | .error e => return e
    | .ok expected =>
      let after ← match ← viewState inp "X03" 0 with
        | .ok h => pure h | .error f => return .ofFindings #[f]
      if after != treeBefore then return fail "input_malformed:tree" "declared inputs changed during rendering"
      return .ofFindings (compare expected actual)
  catch _ => return fail "input_unreadable:generator" "cannot read or stage generator inputs"

/-- Preserve ordinary semantic anchors. Text which cannot be a key segment
    (for example a numeric reference or a colon-bearing input field) receives
    a content anchor, with its original identity retained in the message. -/
def core (inp : CoreIn) : IO CoreOut := Shared.withTreeInputs inp do
  let out ← runCore inp
  return {out with findings := out.findings.map fun f =>
    -- ADAPT E-d (TWIN of A23/A28/A41 `safeKeys`; MERGE-RULES M6): re-anchor only an offending segment by `hashAnchor`.
    if (keyLint f.key).isNone then f else
      match f.key.splitOn ":" with
      | cause :: anchors =>
        let fixA := fun (a : String) => if (anchorForm? a).isSome then a else hashAnchor a
        {key := mkKey (if isCauseName cause then cause else "input_malformed") (anchors.map fixA),
         msg := f.msg ++ " (anchor " ++ f.key ++ ")"}
      | [] => f}

def control : Control := {
  id := "X03", family := "edition", scope := "book",
  control := "Certificate generated from facts", redWhen := "any hand difference",
  upstream := "E09", release := "all",
  note := "Native generator, bounded process and dependency snapshots; scope from --release; the certificate_assertions route is A-38's own control (MERGE-RULES M5), not folded here",
  edges := #[{id := "certificate_render", fromPats := #["facts", "facts:u", "record:u", "proof:u", "text:u", "foundations", "companions", "public-docs", "policy", "checker", "evaluation"], toPat := "certificate", check := "certificate_render", status := .built, order := 190}],
  routes := #[{check := "certificate_render", clean := "testdata/chain/X03/clean", plant := "testdata/chain/X03/plant-hand", target := "certificate", key := "row_differs:I.1"}],
  plants := #[
    {check := "certificate_render", fixture := "testdata/chain/X03/plant-numeric-ref", target := "certificate", key := "row_extra:h73475cb40a56"},
    {check := "certificate_render", fixture := "testdata/chain/X03/plant-facts-schema", target := "certificate", key := "input_malformed:facts.json.propositions"},
    {check := "certificate_render", fixture := "testdata/chain/X03/plant-facts-unreadable", target := "certificate", key := "input_unreadable:facts.json"},
    {check := "certificate_render", fixture := "testdata/chain/X03/plant-facts-unavailable", target := "certificate", key := "facts_unavailable"},
    {check := "certificate_render", fixture := "testdata/chain/X03/plant-facts-source-missing", target := "certificate", key := "input_missing:Certificate/Facts.lean"},
    {check := "certificate_render", fixture := "testdata/chain/X03/plant-row-missing", target := "certificate", key := "row_missing:I.1"},
    {check := "certificate_render", fixture := "testdata/chain/X03/plant-header", target := "certificate", key := "section_differs:CERTIFICATE.md:preamble"},
    {check := "certificate_render", fixture := "testdata/chain/X03/plant-view-missing", target := "certificate", key := "input_missing:CERTIFICATE.md"},
    {check := "certificate_render", fixture := "testdata/chain/X03/plant-view-unreadable", target := "certificate", key := "input_unreadable:CERTIFICATE.md"},
    {check := "certificate_render", fixture := "testdata/chain/X03/plant-facts-missing", target := "certificate", key := "input_missing:facts.json"},
    {check := "certificate_render", fixture := "testdata/chain/X03/plant-facts-empty", target := "certificate", key := "input_empty:facts.json"},
    {check := "certificate_render", fixture := "testdata/chain/X03/plant-facts-malformed", target := "certificate", key := "input_malformed:facts.json"},
    {check := "certificate_render", fixture := "testdata/chain/X03/plant-record-missing", target := "certificate", key := "input_missing:review/I/01.toml"}
  ],
  -- render begin
  inputs := #["lakefile.lean", "fresh facts.json emitted by Certificate/Facts.lean", "facts.json", "units/units.json", "review/terms.toml", "review/I/NN.toml", "heath/I/NN.md", "all shipped Lean sources", "lake-manifest.json", "Elements/**", "docs/reports/gaps-book-I.md", "CERTIFICATE.md", "Certificate/Facts.lean", "lakefile.toml", "lean-toolchain"],
  -- render end
  compared := #[{ check := "certificate_render", input := "CERTIFICATE.md" }],
  causes := #["generator_failed", "generator_empty", "input_unwired", "facts_unavailable", "row_differs", "row_missing", "row_extra", "section_differs", "bytes_differ", "differs", "missing_section", "extra_section"],
  cores := #[("certificate_render", .global core)]
}
end V1.Controls.X03

/-! ## Adapter -/
