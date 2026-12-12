import V1.Controls.Core
import V1.Controls.Adapt
import V1.Controls.Shared.TreeInputs
import Fidelity.Scan
-- render begin
import V1.Controls.Shared.Views
-- render end

namespace V1.Controls.X04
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
  let mut seen : Std.HashMap String Nat := ({} : Std.HashMap String Nat).insert key 1
  let mut used : Std.HashSet String := ({} : Std.HashSet String).insert key
  let mut fenced := false
  let ls := (md.splitOn "\n").toArray
  for i in [:ls.size] do
    let line := ls[i]!
    if (trimStr line).startsWith "```" || (trimStr line).startsWith "~~~" then fenced := !fenced
    let heading := !fenced && (if page then line.startsWith "## " else line.startsWith "#")
    if heading then
      out := out.push (key, body)
      let base := slug (trimStr (String.ofList (line.toList.dropWhile (· == '#'))))
      let mut n := seen.getD base 0
      let mut cand := base ++ (if n == 0 then "" else s!"-{n}")
      while used.contains cand do
        n := n + 1
        cand := s!"{base}-{n}"
      key := cand
      seen := seen.insert base (n + 1)
      used := used.insert cand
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
  if fs.isEmpty && a.map (·.1) != b.map (·.1) then
    let mut moved := "order"
    for i in [:min a.size b.size] do
      if a[i]!.1 != b[i]!.1 then moved := a[i]!.1; break
    fs := fs.push {key := "bytes_differ:" ++ path ++ "#" ++ moved, msg := "committed section order differs from generated order"}
  return fs

def compare (expected actual : String) : Array Finding :=
  if expected == actual then #[] else
    let fs := sectionDiffs expected actual "GRAPH.md" false
    if fs.isEmpty then #[{key := "bytes_differ:GRAPH.md:content", msg := "generated and committed GRAPH.md differ"}] else fs

private def runCore (inp : CoreIn) : IO CoreOut := do
  try
    let treeBefore ← match ← viewState inp "X04" 0 with
      | .ok h => pure h | .error f => return .ofFindings #[f]
    if let .error f ← releaseScope inp then return .ofFindings #[f]
    let actual ← match ← checked inp.tree "GRAPH.md" with
      | .ok s => pure s | .error f => return .ofFindings #[f]
    if let .error f ← preflight inp then return .ofFindings #[f]
    -- render begin
    match ← render inp "X04" 0 inp.tree with
    -- render end
    | .error e => return e
    | .ok expected =>
      let after ← match ← viewState inp "X04" 0 with
        | .ok h => pure h | .error f => return .ofFindings #[f]
      if after != treeBefore then return fail "input_malformed:tree" "declared inputs changed during rendering"
      return .ofFindings (compare expected actual)
  catch _ => return fail "input_unreadable:generator" "cannot read generator inputs"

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
  id := "X04", family := "edition", scope := "book",
  control := "Graph generated from facts", redWhen := "any hand difference",
  upstream := "E09", release := "all",
  note := "Native generator, bounded process and dependency snapshots; frozen engine integration gaps recorded in NOTES.md",
  edges := #[{id := "graph_render", fromPats := #["facts", "facts:u", "text:u", "foundations", "policy", "checker", "evaluation"], toPat := "graph", check := "graph_render", status := .built, order := 200}],
  routes := #[{check := "graph_render", clean := "testdata/chain/X04/clean", plant := "testdata/chain/X04/plant-hand", target := "graph", key := "differs:GRAPH.md#from-heaths-references"}],
  plants := #[
    {check := "graph_render", fixture := "testdata/chain/X04/plant-facts-schema", target := "graph", key := "input_malformed:facts.json.propositions"},
    {check := "graph_render", fixture := "testdata/chain/X04/plant-facts-change", target := "graph", key := "differs:GRAPH.md#from-the-lean"},
    {check := "graph_render", fixture := "testdata/chain/X04/plant-heath-change", target := "graph", key := "differs:GRAPH.md#from-heaths-references"},
    {check := "graph_render", fixture := "testdata/chain/X04/plant-view-missing", target := "graph", key := "input_missing:GRAPH.md"},
    {check := "graph_render", fixture := "testdata/chain/X04/plant-view-unreadable", target := "graph", key := "input_unreadable:GRAPH.md"},
    {check := "graph_render", fixture := "testdata/chain/X04/plant-facts-missing", target := "graph", key := "input_missing:facts.json"},
    {check := "graph_render", fixture := "testdata/chain/X04/plant-facts-empty", target := "graph", key := "input_empty:facts.json"},
    {check := "graph_render", fixture := "testdata/chain/X04/plant-facts-malformed", target := "graph", key := "input_malformed:facts.json"},
    {check := "graph_render", fixture := "testdata/chain/X04/plant-heath-missing", target := "graph", key := "input_missing:heath/I/01.md"}
  ],
  -- render begin
  inputs := #["facts.json", "units/units.json", "review/terms.toml", "review/I/NN.toml", "heath/I/NN.md", "Elements/**", "docs/reports/gaps-book-I.md", "GRAPH.md"],
  -- render end
  compared := #[{ check := "graph_render", input := "GRAPH.md" }],
  causes := #["counts_inconsistent", "generator_failed", "generator_empty", "input_unwired", "facts_unavailable", "row_differs", "row_missing", "row_extra", "section_differs", "bytes_differ", "differs", "missing_section", "extra_section"],
  cores := #[("graph_render", .global core)]
}
end V1.Controls.X04

/-! ## Adapter -/
