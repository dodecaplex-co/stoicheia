import V1.Controls.Core
import V1.Controls.Adapt
import V1.Controls.Shared.TreeInputs
import Fidelity.Scan
-- render begin
import V1.Controls.Shared.Views
-- render end

namespace V1.Controls.E13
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
  -- The native template starts its footer at the final navigation line.
  -- No region API is exported, so retain that explicit boundary here.
  let mut footerIndex? : Option Nat := none
  let mut scanFence := false
  for i in [:ls.size] do
    let t := trimStr ls[i]!
    if t.startsWith (String.ofList (List.replicate 3 (Char.ofNat 96))) || t.startsWith "~~~" then scanFence := !scanFence
    else if page && !scanFence && t.startsWith "[Book I](index.md)" then footerIndex? := some i
  for i in [:ls.size] do
    let line := ls[i]!
    if (trimStr line).startsWith "```" || (trimStr line).startsWith "~~~" then fenced := !fenced
    if page && footerIndex? == some i then
      out := out.push (key, body)
      key := "foot"
      body := ""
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
  if fs.isEmpty && a != b then
    for i in [:max a.size b.size] do
      if a[i]? != b[i]? then
        let k := (a[i]?.map (·.1)).getD ((b[i]?.map (·.1)).getD "head")
        fs := fs.push {key := "differs:" ++ path ++ "#" ++ k, msg := firstDifference expected actual}
        break
  return fs

def compare (n : Nat) (expected actual : String) : Array Finding :=
  -- render begin
  attributionFindings s!"book/I/{pad2 n}.md" expected actual ++
    (if expected == actual then #[] else sectionDiffs expected actual s!"book/I/{pad2 n}.md" true)
  -- render end

private def runCore (inp : CoreIn) (u : BookIUnit) : IO CoreOut := do
  try
    let treeBefore ← match ← viewState inp "E13" u.num with
      | .ok h => pure h | .error f => return .ofFindings #[f]
    let actual ← match ← checked inp.tree s!"book/I/{pad2 u.num}.md" with
      | .ok s => pure s | .error f => return .ofFindings #[f]
    if let .error f ← preflight inp then return .ofFindings #[f]
    -- render begin
    match ← render inp "E13" u.num inp.tree (some actual) with
    -- render end
    | .error e => return e
    | .ok expected =>
      let after ← match ← viewState inp "E13" u.num with
        | .ok h => pure h | .error f => return .ofFindings #[f]
      if after != treeBefore then return fail "input_malformed:tree" "declared inputs changed during rendering"
      return .ofFindings (compare u.num expected actual)
  catch _ => return fail "input_unreadable:generator" "cannot read generator inputs"

/-- Preserve ordinary semantic anchors. Text which cannot be a key segment
    (for example a numeric reference or a colon-bearing input field) receives
    a content anchor, with its original identity retained in the message. -/
def core (inp : CoreIn) (u : BookIUnit) : IO CoreOut := Shared.withTreeInputs inp do
  let out ← runCore inp u
  return {out with findings := out.findings.map fun f =>
    -- ADAPT E-d (TWIN of A23/A28/A41 `safeKeys`; MERGE-RULES M6): re-anchor only an offending segment by `hashAnchor`.
    if (keyLint f.key).isNone then f else
      match f.key.splitOn ":" with
      | cause :: anchors =>
        let fixA := fun (a : String) => if (anchorForm? a).isSome then a else hashAnchor a
        {key := mkKey (if isCauseName cause then cause else "input_malformed") (anchors.map fixA),
         msg := f.msg ++ " (anchor " ++ f.key ++ ")"}
      | [] => f}

-- render begin
def compareIndex (path expected actual : String) : Array Finding :=
  attributionFindings path expected actual ++
    (if expected == actual then #[] else sectionDiffs expected actual path false)

private def runIndexCore (inp : CoreIn) : IO CoreOut := Shared.withTreeInputs inp do
  try
    let before ← match ← viewState inp "index" 0 with
      | .ok s => pure s | .error f => return .ofFindings #[f]
    let mut actual : Array (String × String) := #[]
    for path in #["book/I/index.md", "book/I/front.md"] do
      match ← checked inp.tree path with
      | .error f => return .ofFindings #[f]
      | .ok s => actual := actual.push (path,s)
    if let .error f ← preflight inp then return .ofFindings #[f]
    let outputs ← match ← renderIndex inp with
      | .ok o => pure o | .error e => return e
    let after ← match ← viewState inp "index" 0 with
      | .ok s => pure s | .error f => return .ofFindings #[f]
    if before != after then return fail "input_malformed:tree" "declared inputs changed during rendering"
    return .ofFindings (outputs.flatMap fun (path,text) => compareIndex path text ((actual.find? (·.1 == path)).get!.2))
  catch _ => return fail "input_unreadable:generator" "cannot read index generator inputs"

def indexCore (inp : CoreIn) : IO CoreOut := do
  return safeKeys (← runIndexCore inp)
-- render end

-- counts begin (gofaster8 lane `counts`, RATCHET M3 item (a): no count in a shipped text is typed)
/-- A count file as `v1 render --only counts` writes it, beside the committed one. `fillCounts` changes nothing but
    the count markers and README's Book I row, so a difference is a hand edit there or a source that moved: one
    finding per file, its first differing line in the message. -/
def compareCounts (path expected actual : String) : Array Finding := Id.run do
  if expected == actual then return #[]
  let key := "differs:" ++ path ++ "#counts"
  let xs := (expected.splitOn "\n").toArray
  let ys := (actual.splitOn "\n").toArray
  for k in [:max xs.size ys.size] do
    if xs[k]? != ys[k]? then
      return #[{key, msg := s!"line {k+1}: written {clipStr (xs[k]?.getD "<absent>") 160}; committed {clipStr (ys[k]?.getD "<absent>") 160}"}]
  return #[{key, msg := "byte difference"}]

private def runCountsCore (inp : CoreIn) : IO CoreOut := Shared.withTreeInputs inp do
  try
    let before ← match ← viewState inp "counts" 0 with
      | .ok s => pure s | .error f => return .ofFindings #[f]
    let mut actual : Array (String × String) := #[]
    for path in V1.Views.countFiles do
      match ← checked inp.tree path with
      | .error f => return .ofFindings #[f]
      | .ok s => actual := actual.push (path,s)
    if let .error f ← preflight inp then return .ofFindings #[f]
    let outputs ← match ← renderCounts inp with
      | .ok o => pure o | .error e => return e
    let after ← match ← viewState inp "counts" 0 with
      | .ok s => pure s | .error f => return .ofFindings #[f]
    if before != after then return fail "input_malformed:tree" "declared inputs changed during rendering"
    return .ofFindings (outputs.flatMap fun (path,text) => compareCounts path text ((actual.find? (·.1 == path)).get!.2))
  catch _ => return fail "input_unreadable:generator" "cannot read counts generator inputs"

def countsCore (inp : CoreIn) : IO CoreOut := do
  return safeKeys (← runCountsCore inp)
-- counts end

def control : Control := {
  id := "E13", family := "edition", scope := "unit",
  -- render begin
  folds := #["A-44"],
  -- render end
  control := "Page generated from facts and record", redWhen := "any hand difference",
  upstream := "E09 E10", release := "all",
  -- render begin
  note := "Compiled native views, dependency snapshots, attribution and used-here guards",
  -- render end
  -- render begin
  edges := #[{id := "page_render", fromPats := #["facts", "facts:u", "record:u", "text:u", "proof:u", "commentary:u", "figures:u", "foundations", "bookzero", "companions", "overlaps", "policy", "checker", "evaluation"], toPat := "page:u", check := "page_render", status := .built, order := 170},
    -- index: `V1.Views.index` reads `docs/reports/gaps-book-I.md`, a `public-docs` file (S5 wave 2, E13 F1; C6)
    {id := "index_render", fromPats := #["facts", "facts:u", "record:u", "text:u", "public-docs", "evaluation", "checker"], toPat := "index", check := "index_render", status := .built, order := 1800},
    -- counts: the count markers and README's Book I row (gofaster8 lane `counts`)
    {id := "counts_render", fromPats := #["facts", "facts:u", "record:u", "text:u", "foundations", "overlaps", "public-docs", "evaluation", "checker"], toPat := "index", check := "counts_render", status := .built, order := 1810}],
  routes := #[{check := "page_render", clean := "testdata/chain/E13/clean", plant := "testdata/chain/E13/plant-hand", target := "page:I.1", key := "differs:book/I/01.md#in-lean"},
    {check := "index_render", clean := "testdata/chain/E13/clean", plant := "testdata/chain/E13/plant-index-hand", target := "index", key := "differs:book/I/index.md#book-i"},
    {check := "counts_render", clean := "testdata/chain/E13/clean", plant := "testdata/chain/E13/plant-count-hand", target := "index", key := "differs:README.md#counts"}],
  -- render end
  plants := #[
    -- render begin
    {check := "index_render", fixture := "testdata/chain/E13/plant-index-attribution-old", target := "index", key := "other_attribution:book/I/index.md"},
    {check := "index_render", fixture := "testdata/chain/E13/plant-front-attribution-old", target := "index", key := "other_attribution:book/I/front.md"},
    {check := "index_render", fixture := "testdata/chain/E13/plant-front-hand", target := "index", key := "differs:book/I/front.md#definitions"},
    -- render end
    -- render begin
    {check := "page_render", fixture := "testdata/chain/E13/plant-attribution-old", target := "page:I.1", key := "other_attribution:book/I/01.md"},
    {check := "page_render", fixture := "testdata/chain/E13/plant-attribution-altered", target := "page:I.1", key := "attribution_altered:book/I/01.md"},
    {check := "page_render", fixture := "testdata/chain/E13/plant-used-here", target := "page:I.1", key := "used_here_mismatch:book/I/01.md"},
    -- render end
    {check := "page_render", fixture := "testdata/chain/E13/plant-footer", target := "page:I.1", key := "differs:book/I/01.md#foot"},
    {check := "page_render", fixture := "testdata/chain/E13/plant-facts-schema", target := "page:I.1", key := "input_malformed:facts.json.propositions"},
    {check := "page_render", fixture := "testdata/chain/E13/plant-record-change", target := "page:I.1", key := "differs:book/I/01.md#in-lean"},
    {check := "page_render", fixture := "testdata/chain/E13/plant-extra-section", target := "page:I.1", key := "extra_section:book/I/01.md#notes"},
    {check := "page_render", fixture := "testdata/chain/E13/plant-rests-change", target := "page:I.1", key := "differs:book/I/01.md#what-it-rests-on"},
    {check := "page_render", fixture := "testdata/chain/E13/plant-view-missing", target := "page:I.1", key := "input_missing:book/I/01.md"},
    {check := "page_render", fixture := "testdata/chain/E13/plant-view-unreadable", target := "page:I.1", key := "input_unreadable:book/I/01.md"},
    {check := "page_render", fixture := "testdata/chain/E13/plant-facts-missing", target := "page:I.1", key := "input_missing:facts.json"},
    {check := "page_render", fixture := "testdata/chain/E13/plant-facts-empty", target := "page:I.1", key := "input_empty:facts.json"},
    {check := "page_render", fixture := "testdata/chain/E13/plant-facts-malformed", target := "page:I.1", key := "input_malformed:facts.json"},
    {check := "page_render", fixture := "testdata/chain/E13/plant-record-missing", target := "page:I.1", key := "input_missing:review/I/01.toml"},
    {check := "page_render", fixture := "testdata/chain/E13/plant-heath-missing", target := "page:I.1", key := "input_missing:heath/I/01.md"}
  ],
  -- render begin
  inputs := #["facts.json", "units/units.json", "review/terms.toml", "review/I/NN.toml", "heath/I/NN.md", "Elements/**", "docs/reports/gaps-book-I.md", "docs/reports/overlaps.md", "book/I/NN.md", "figures/I/NN*.svg", "mishnah/I/NN.md", "reading/I/NN.md", "heath/I/front.md", "mishnah/intro/I.md", "book/I/index.md", "book/I/front.md",
    -- counts: the count files beside mishnah/intro/I.md, and the lock
    "README.md", "RELEASE-NOTES.md", "docs/FORMALIZATION.md", "docs/briefs/book-I.md", "Certificate/FIELDS.md", "Certificate/axioms.lock"],
  -- render end
  -- render begin
  compared := #[{ check := "page_render", input := "book/I/NN.md" },
    {check := "index_render", input := "book/I/index.md"}, {check := "index_render", input := "book/I/front.md"}],
  -- render end
  -- render begin
  causes := #["generator_failed", "generator_empty", "input_unwired", "facts_unavailable", "row_differs", "row_missing", "row_extra", "section_differs", "bytes_differ", "differs", "missing_section", "extra_section", "attribution_absent", "attribution_altered", "other_attribution", "attribution_wrong", "used_here_mismatch"],
  -- render end
  -- render begin
  cores := #[("page_render", .unit core), ("index_render", .global indexCore), ("counts_render", .global countsCore)]
  -- render end
}
end V1.Controls.E13

/-! ## Adapter -/
