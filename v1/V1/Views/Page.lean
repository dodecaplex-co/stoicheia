import V1.Views.Review
import V1.Views.Listing
import V1.Views.Markdown
namespace V1.Views
open Lean
def bracketDefault : String := "_Heath prints this whole proposition in square brackets; the mishnah tells why._"
def tacitCredit : String := "<sub>The tacit rules follow the System E of Jeremy Avigad, Edward Dean and John Mumma, read alongside LeanEuclid (Logan Murphy, Kaiyu Yang, Jialiang Sun, Zhaoyu Li, Anima Anandkumar and Xujie Si).</sub>"
def tableKey : String := "_Postulates, definitions, Common Notions and tacit rules: all that this proof rests on, counting those of the propositions it cites. The last two rows say which of the postulates, definitions and tacit rules its own Lean calls, in the proof or a helper written for it, and which it does not call but reaches through lemmas, of Book Zero or shared (a proposition it cites may rest on these too); the rest come in only through the propositions it cites or the Common Notions._"
def tableKeyEach : String := "_Postulates, definitions, Common Notions and tacit rules: all that each proof rests on, counting those of the propositions it cites. The last two rows say which of the postulates, definitions and tacit rules its own Lean calls, in the proof or a helper written for it, and which it does not call but reaches through lemmas, of Book Zero or shared (a proposition it cites may rest on these too); the rest come in only through the propositions it cites or the Common Notions._"
def keptKey : String := "_Kept by superposition: the rule of superposition assumes that a triangle laid down keeps its area, as it keeps its sides and angles; no proof supplies this. I.4's proof uses the kept area, and every proof that rests on I.4, directly or through other propositions, rests on it too._"
def mishnahLead : String := "_Our commentary: why Euclid's proof, and ours, look as they do._"
def jumpLinks : String := "[Euclid's proof](#euclids-proof) · [Mishnah](#mishnah) · [In Lean](#in-lean) · [What it rests on](#what-it-rests-on)"

def refSequenceLess (a b : Array String) : Bool := Id.run do
 for (x,y) in a.zip b do
  if refKey x != refKey y then return refLess x y
 return a.size < b.size

/-- The line under a page's table that names the shared steps its Lean calls on, each with the propositions it brings
    in. S12 (probe 2, round 2; R655.3): every one of them, as the certificate's shared steps give them (an entry is
    under a step's Called by exactly when the step is in its `shared_steps`), and as its introduction says ("Each
    proposition's page names those steps"). The line named only the steps that two entries or more call on, so I.47's
    named two of its six and left out `Prop17.acute`, which brings in I.17. `_users` is kept for the callers. -/
def sharedStepsLine (steps : Array Json) (book up : String) (_users : Json) : String := Id.run do
 let mut groups : Array (Array String × Array Json) := #[]
 for s in steps do
  let refs := sortRefs (strs s "brings_in")
  if let some ix := groups.findIdx? (·.1 == refs) then groups := groups.modify ix (fun (r,a) => (r,a.push s))
  else groups := groups.push (refs,#[s])
 groups := groups.qsort (fun a b => refSequenceLess a.1 b.1)
 let parts := groups.map fun (refs,steps) =>
  let names := (steps.qsort fun a b => naturalLess (stepName (str a "name") book) (stepName (str b "name") book)).map fun s => s!"[`{stepName (str s "name") book}`]({up}{str s "file"}#L{(jf s "line").compress})"
  s!"{txt names ", "} ({txt refs ", "})"
 if parts.isEmpty then return ""
 return s!"Some of these come in through the [shared steps]({up}CERTIFICATE.md#shared-steps) its Lean calls on: " ++ txt parts "; " ++ "."

def definitionsNotCounted (refs : Refs) (defs : Array String) : String := Id.run do
 let counted := defs.map (fun d => "I." ++ d.replace "Definition" "")
 let meanings := #[("I.10","is `IsRightAngle` in Lean"),("I.23","is `Parallel` in Lean"),("III.3","is `CirclesTouchAt`, `TouchesInternallyAt` and `TouchesExternallyAt` in Lean"),("III.4","is said in Lean by the perpendiculars from the centre, `‖E F‖ = ‖E G‖`"),("III.5","is said in Lean by the perpendiculars from the centre, `‖E H‖ < ‖E K‖`"),("III.11","is said in Lean by the equal angles in the segments")]
 let parts := refs.defs.filterMap fun d =>
  if counted.contains d then none else
  let lean := (meanings.find? (·.1 == d)).map (·.2) |>.getD "is said in Lean's own terms"
  some s!"Def. {d} {lean}"
 if parts.isEmpty then return ""
 let what := if parts.size == 1 then "a definition rather than an assumption, so the row of definitions taken as axioms does not count it" else "definitions rather than assumptions, so the row of definitions taken as axioms does not count them"
 return "_Euclid's " ++ txt parts " and " ++ s!", {what}._"

def throughMark (sites : Array Json) (book up : String) : String :=
 let sites := sites.qsort fun a b => naturalLess (stepName (str a "name") book) (stepName (str b "name") book)
 let named := sites.map fun s => s!"[`{stepName (str s "name") book}`]({up}{str s "file"}#L{(jf s "line").compress})"
 let named := if named.size > 3 then named.extract 0 3 |>.push s!"{named.size-3} other lemma{plural (named.size-3)}" else named
 " (through " ++ andList named ++ ")"

def axiomKind (p : String) : String :=
 if p.endsWith "Tacit/Magnitudes.lean" then "Rules of magnitude"
 else if #["Tacit/Constructions.lean","Tacit/Diagram.lean"].any (p.endsWith ·) then "Reading the figure"
 else if #["Tacit/Metric.lean","Tacit/Transfer.lean"].any (p.endsWith ·) then "Lengths, angles and areas"
 else if p.endsWith "Tacit/Superposition.lean" then "Superposition" else "Other"
def tacitKey (book up : String) (cited marked unmarked : Bool) : String :=
 let intro := if book == "I" then "index.md" else "../I/index.md"
 let rest := if cited then "a proposition it cites or a Common Notion" else "a Common Notion"
 let used := if !marked then "_" else
  "_(used here) marks a rule this proof's own Lean calls, in the proof or a helper written for it; (through …) marks one its own Lean does not call but reaches through the lemmas named, of " ++ s!"[Book Zero]({up}Elements/Figure) or shared" ++ (if cited then ", though a proposition it cites may rest on it too" else "") ++ (if unmarked then s!"; and a rule with no mark comes in only through {rest}. " else ". ")
 used ++ s!"The names in brackets are System E's: an Intersection rule says when straight lines and circles must meet, and an Intersections rule takes a point where they do (see [Book I's introduction]({intro}))._"

def restsOn (p : Json) (attached : Array (Json × Refs)) (refs : Refs) (book : String) (i : Inputs) : String := Id.run do
 let columns := #[(p,refs)] ++ attached
 let up := "../../"
 let mut lines := if attached.isEmpty then #["| | |","|---|---|"] else
  let labels := #["Proposition"] ++ attached.map (attachedLabel ∘ Prod.fst)
  #["| | " ++ txt labels " | " ++ " |","|---|" ++ txt (labels.map fun _ => "---|") ""]
 let row := fun (name : String) (f : Json → Refs → String) => s!"| {name} | " ++ txt (columns.map fun (e,r) => f e r) " | " ++ " |"
 lines := lines.push (row "Heath's references" (fun _ r => orElse (heathRefsText r book) "none"))
 if p == .null || str p "status" == "sketched" then return txt lines ++ "\n\n_Not yet proved in Lean, so what the Lean rests on is not yet known._\n"
 let done := columns.filter fun (p,_) => str p "status" != "sketched"
 let lean := fun (f : Json → String) (e : Json) (_ : Refs) => if str e "status" == "sketched" then "not yet proved" else f e
 lines := lines.push (row "Lean cites" (lean fun e => orElse (txt ((sortRefs (strs e "cites")).map (propLink · book)) ", ") "no propositions"))
 lines := lines.push (row "Postulates" (lean fun e => orElse (romanList (axiomGroups e).1 "Postulate") "none"))
 lines := lines.push (row "Definitions taken as axioms" (lean fun e => orElse (definitionList (axiomGroups e).2.1) "none"))
 lines := lines.push (row "Common Notions" (lean fun e => orElse (txt ((sorted (unique (strs e "common_notions"))).map (·.replace "C.N. " "")) ", ") "none"))
 lines := lines.push (row "Tacit rules" (lean fun e => s!"{(axiomGroups e).2.2.1.size} (listed below)"))
 if done.any (keepsArea ∘ Prod.fst) then lines := lines.push (row "Kept by superposition" (lean fun e => if keepsArea e then "`Tacit.superposition` (superposition, keeping area)" else "none used"))
 if done.any (fun (e,_) => !(axiomGroups e).2.2.2.isEmpty) then lines := lines.push (row "Other axioms" (lean fun e => s!"{(axiomGroups e).2.2.2.size} (listed below)"))
 lines := lines.push (row "Its own Lean calls" (lean fun e => rulesSummary (strs e "own_axioms")))
 lines := lines.push (row "Through lemmas" (lean fun e => rulesSummary ((jp (jf e "inherited")).map (·.1))))
 let mut out := txt lines ++ "\n"
 let steps := unique ((done.flatMap fun (e,_) => arr e "shared_steps").map fun s => str s "name")
 let allSteps := done.flatMap fun (e,_) => arr e "shared_steps"
 let steps := steps.map fun name => (allSteps.find? (fun s => str s "name" == name)).getD .null
 let shared := sharedStepsLine steps book up (stepUsers i.facts)
 if !shared.isEmpty then out := out ++ "\n" ++ shared ++ "\n"
 out := out ++ "\n" ++ (if attached.isEmpty then tableKey else tableKeyEach) ++ "\n"
 if done.any (keepsArea ∘ Prod.fst) then out := out ++ "\n" ++ keptKey ++ "\n"
 let (_,defs,tacit,other) := axiomGroups p
 let unlisted := definitionsNotCounted refs defs
 if !unlisted.isEmpty then out := out ++ "\n" ++ unlisted ++ "\n"
 if done.any (fun (e,_) => str e "status" == "proved-pending") then out := out ++ "\n_This proof is complete, but it cites propositions that are still only stated, so the list above will grow when they are proved._\n"
 let mut only : Array (String × String) := #[]
 for (e,_) in done.extract 1 done.size do
  let (_,_,t,o) := axiomGroups e
  for ax in t ++ o do
   if !(strs p "axioms").contains ax && !only.any (·.1 == ax) then only := only.push (ax,attachedMark e)
 if !tacit.isEmpty || !other.isEmpty || !only.isEmpty then
  let mut rules := if tacit.size == 1 then "tacit rule" else "tacit rules"
  if !other.isEmpty then rules := rules ++ s!" and {other.size} other axiom{plural other.size}"
  let own := strs p "own_axioms"; let inherited := jf p "inherited"
  let unmarked := (tacit ++ other).any fun a => !own.contains a && !has inherited a
  let marked := (tacit ++ other).any (!own.contains ·)
  let cited := !(arr p "cites").isEmpty
  let mut summary := s!"The {tacit.size} {rules} beneath this proof" ++ (if cited then ", counting those of the propositions it cites" else "")
  if !only.isEmpty then
   let marks := (unique (only.map (·.2))).qsort fun a b => a == "porism" && b != "porism"
   let where_ := txt (marks.map fun m => if m == "porism" then "its porism" else m) " and "
   let where_ := rxSub "`([^`]+)`" (fun m => "<code>" ++ group where_ m "1" ++ "</code>") where_
   summary := summary ++ s!", and {only.size} more beneath {where_}"
  out := out ++ s!"\n<details><summary>{summary}</summary>\n\n" ++ tacitKey book up cited marked unmarked ++ "\n\n"
  for kind in #["Reading the figure","Lengths, angles and areas","Superposition","Rules of magnitude","Other"] do
   let axs := (sorted (tacit ++ other ++ only.map (·.1))).filter fun a =>
    let k := if a.startsWith "Tacit." then axiomKind (str (jf i.docs a) "file") else "Other"
    k == kind
   if axs.isEmpty then continue
   out := out ++ s!"**{kind}**\n\n"
   for a in axs do
    let d := jf i.docs a; let path := str d "file"; let name := a.replace "Tacit." ""
    let mut here := if let some (_,mark) := only.find? (·.1 == a) then " (" ++ mark ++ ")" else if !marked then "" else if own.contains a then " (used here)" else if has inherited a then throughMark (arr inherited a) book up else ""
    if a == "Tacit.superposition" && keepsArea p then here := here ++ " (superposition, keeping area)"
    out := out ++ (if path.isEmpty then s!"- `{name}`{here}: not declared in `Elements/Foundations/`\n" else s!"- [`{name}`]({up}{path}#L{(jf d "line").compress}){here}: {str d "doc"}\n")
   out := out ++ "\n"
  out := out ++ "</details>\n"
 return out

def scanUrl (vol leaf : String) : String := "https://archive.org/details/" ++ (if vol == "1" then "thirteenbookseu02heibgoog" else "thirteenbookseu00heibgoog") ++ "/page/" ++ leaf
def scanVolume (source : String) : String :=
 let vol := (rx "vol\\. (\\d+)" source)[0]?.map (group source · "1") |>.getD ""
 if #["1","2"].contains vol then vol else ""
def leafLinks (leaves : Array String) (vol : String) : String := andList (leaves.map fun l => s!"[{l}]({scanUrl vol l})")
def linkScans (source : String) : String := Id.run do
 let vol := scanVolume source
 let source := if vol.isEmpty then source else rxSub "scan leaves (n\\d+)[–-](n\\d+)|scan leaf (n\\d+)|(figures?) on (n\\d+(?:(?:, | and )n\\d+)*)" (fun m =>
  let first := group source m "1"; let last := group source m "2"; let one := group source m "3"
  if !first.isEmpty then s!"[scan leaves {first}–{last}]({scanUrl vol first})"
  else if !one.isEmpty then s!"[scan leaf {one}]({scanUrl vol one})"
  else
   let figs := group source m "4"; let on := group source m "5"; let leaves := (rx "n\\d+" on).map (group on ·)
   if leaves.size == 1 then s!"[{figs} on {leaves[0]!}]({scanUrl vol leaves[0]!})" else figs ++ " on " ++ leafLinks leaves vol) source
 return rxSub "(Internet Archive scan )([A-Za-z0-9_.-]*[A-Za-z0-9_])" (fun m => group source m "1" ++ s!"[{group source m "2"}](https://archive.org/details/{group source m "2"})") source

def euclidsText (source : String) : String :=
 let s := rxSub "^Source:\\s*" (fun _ => "") source
 let s := s.replace "The Thirteen Books of Euclid's Elements" "*The Thirteen Books of Euclid's Elements*"
 "<sub>Euclid's text: " ++ linkScans s ++ "</sub>"
def heathFigureNote (source : String) : String :=
 let vol := scanVolume source
 let m := (rx "figures? on (n\\d+(?:(?:, | and )n\\d+)*)" source)[0]?
 if vol.isEmpty || m.isNone then "_Euclid's figure, with Heath's letters, is still to be drawn._" else
 let m := m.get!; let on := group source m "1"; let leaves := (rx "n\\d+" on).map (group on ·)
 let where_ := if leaves.size == 1 then s!"[scan leaf {leaves[0]!}]({scanUrl vol leaves[0]!})" else "scan leaves " ++ leafLinks leaves vol
 if (group source m).startsWith "figures" then s!"_Euclid's figures, with Heath's letters, are still to be drawn; until then, Heath's own are on {where_}._"
 else s!"_Euclid's figure, with Heath's letters, is still to be drawn; until then, Heath's own is on {where_}._"
def figureNote (r : Json) : String :=
 let fig := jf r "figure"
 let lead := if truth (jf fig "every_case") then "Drawn for every case" else if truth (jf fig "some_cases") then "Drawn for some of its cases" else "Drawn for one case"
 txt ((if has fig "case" then #[lead ++ ": " ++ rstrip (str fig "case") "." ++ "."] else #[]) ++ (if has fig "note" then #[str fig "note"] else #[])) " "

def pageNav (book : String) (n count : Nat) (scope : Array String := #["I"]) : String :=
 let books := books.filter (fun b => scope.contains b.1)
 let ix := (books.findIdx? (·.1 == book)).getD 0
 let prev := if n > 1 then s!"[← {book}.{n-1}]({pad (n-1)}.md)" else if ix > 0 then let (b,c) := books[ix-1]!; s!"[← {b}.{c}](../{b}/{pad c}.md)" else ""
 let next := if n < count then s!"[{book}.{n+1} →]({pad (n+1)}.md)" else if ix+1 < books.size then s!"[{books[ix+1]!.1}.1 →](../{books[ix+1]!.1}/01.md)" else ""
 txt ((#[s!"[Book {book}](index.md)",prev,next]).filter (!·.isEmpty)) " · "

/-- U4, independent of restsOn's marker construction. Only rule bullet labels
    in the dependencies section count; the explanatory key and axiom docs do not. -/
def usedHereMatches (p : Json) (text : String) : Bool := Id.run do
 let (_,_,tacit,other) := axiomGroups p
 let listed := tacit ++ other
 let own := strs p "own_axioms"
 let expected := if str p "status" == "sketched" || listed.all own.contains then #[]
   else (listed.filter own.contains).map (·.replace "Tacit." "")
 let mut actual : Array String := #[]
 let mut inside := false
 for line in text.splitOn "\n" do
  if line == "## What it rests on" then inside := true; continue
  if inside && line.startsWith "## " then inside := false
  if !inside || !line.startsWith "- " then continue
  -- Match the label and its marks, stopping before the documentation's colon.
  let labelPart := (line.splitOn ": ").headD line
  if contains labelPart "(used here)" then
   let labels := rx "^- (?:\\[)?`([^`]+)`" labelPart
   if labels.size != 1 then return false
   actual := actual.push (group labelPart labels[0]! "1")
 return sorted actual == sorted expected

/-- S10 (probe 2, round 2; R655.3): the anchors a page text carries, `<a id='x'></a>` or `<a name="x"></a>`, in order,
    a repeat kept. A link lands on the first of a name; the page is refused when one is named twice. -/
def pageAnchors (text : String) : Array String :=
 (rx "<a\\s+(?:id|name)=['\"]([^'\"]+)['\"]" text).map (group text · "1")

def pageFor (book : String) (n : Nat) (i : Inputs) : M String := do
 let h := i.heathAt book n
 let (own,por) := splitPorism h
 let refs := heathRefs own book
 let p := jf i.facts s!"{book}.{n}"; let r ← catalogueStep book n (jf i.records s!"{book}.{n}")
 let attached := attachedEntries p i.facts
 let nav := pageNav book n ((books.find? (·.1 == book)).map (·.2) |>.getD 0) (i.publishedBooks.getD #["I"])
 let figure ← optionalText s!"figures/{book}/{pad n}.svg"
 let mishnah ← optionalText s!"mishnah/{book}/{pad n}.md"
 -- Commentary is mandatory on the Book I cut; missing it is a structured error.
 if book == "I" && mishnah.isNone then badAt s!"mishnah/{book}/{pad n}.md" "missing" "required commentary"
 let idea ← optionalText s!"figures/{book}/{pad n}-idea.svg"
 let mut out := #[generated,nav,"",s!"# Book {book}, Proposition {n}","",s!"*{(titles book)[n-1]!}*","",jumpLinks,"",s!"> {if h.bracketed then "[" else ""}{h.enunciation}",""]
 if book == "I" then out := out ++ #[s!"**Lean name:** `Elements.BookI.Prop{n}`",""]
 if h.bracketed then out := out ++ #[bracketDefault,""]
 out := out ++ #[inLeanLine p r h i,""]
 let proof := plain (txt h.proof " ")
 if book == "I" then
  -- S09's guard: the Route item ends where a sentence of the note ends, never inside a quotation
  let route := jf r "route"
  if r != .null && str route "kind" != "euclid" && !quotesBalance (routeDeparture (str route "note")) then
   badAt s!"review/{book}/{pad n}.toml.route.note" "departure-cut" "the Departures line's Route item would end inside a quotation"
  out := out ++ #[departuresLine r i.terms proof,""]
 if let some svg := idea then
  let caption := (rx "<desc>(.*?)</desc>" svg 16)[0]?.map (fun m => normalize (group svg m "1")) |>.getD ""
  out := out ++ #[s!"<p align=\"center\"><img src=\"../../figures/{book}/{pad n}-idea.svg\" alt=\"{caption.replace "\"" "&quot;"}\" width=\"420\"></p>","",s!"<p align=\"center\"><em>{caption}</em></p>",""]
 out := out ++ #["## Euclid's proof",""]
 if figure.isSome then
  let note := figureNote r
  let alt := (s!"Euclid's figure for Proposition {book}.{n}, with Heath's letters" ++ (if note.isEmpty then "" else ". " ++ note)).replace "\"" "&quot;"
  out := out ++ #[s!"<p align=\"center\"><img src=\"../../figures/{book}/{pad n}.svg\" alt=\"{alt}\" width=\"360\"></p>",""]
  if !note.isEmpty then out := out ++ #[s!"<p align=\"center\"><em>{note}</em></p>",""]
 else out := out ++ #[heathFigureNote h.source,""]
 for para in h.proof do out := out ++ #[(if porism para then "<a name=\"porism\"></a>" else "") ++ para,""]
 -- R658.6 (render-r2b): the commentary follows Euclid's proof, and the review's tables, the Lean and what it rests on
 -- come after it (WBTREND, 5.14: long tables sat between the proof and the commentary)
 let mut commentary := stripChars (mishnah.getD "") "\r\n"
 if (← optionalText s!"figures/{book}/{pad n}-modern.svg").isSome then
  commentary ← insertModernFigure commentary s!"<p align=\"center\"><img src=\"../../figures/{book}/{pad n}-modern.svg\" alt=\"The modern way for Proposition {book}.{n}, with Heath's letters\" width=\"360\"></p>" book n
 out := out ++ #["## Mishnah",""]
 if mishnah.isSome then out := out ++ #[mishnahLead,"",withoutMarkers (trim commentary),""] else out := out ++ #["_Commentary to come._",""]
 out := out ++ #["## In Lean","",← fieldTable book n p r attached h i,""]
 let cmap := clauseMap r
 if !cmap.isEmpty then out := out ++ #[cmap,""]
 out := out ++ #[s!"From [`Elements/Book{book}/Prop{pad n}.lean`](../../Elements/Book{book}/Prop{pad n}.lean). " ++ (← howToRead p r proof),""]
 let notes := passageNotes r proof
 if !notes.isEmpty then out := out ++ #[notes,""]
 out := out ++ #[← leanListing book n i (pageAnchors (txt out)),"","## What it rests on","",restsOn p (attached.map fun a => (a,heathRefs (if str a "kind" == "porism" then por else #[]) book)) refs book i]
 let reading ← optionalText s!"reading/{book}/{pad n}.md"
 let further := withoutMarkers (trim (reading.getD ""))
 if !further.isEmpty then out := out ++ #["## Further reading","",further,""]
 out := out ++ #[nav,"","---","",euclidsText h.source,"",tacitCredit,""]
 let result := txt out
 if !usedHereMatches p result then
  badAt s!"book/{book}/{pad n}.md" "used-here-mismatch" "generated used-here marks disagree with own_axioms"
 -- S10's guard: each anchor once on the page
 let anchors := pageAnchors result
 let repeated := unique (anchors.filter fun a => (anchors.filter (· == a)).size > 1)
 if !repeated.isEmpty then
  badAt s!"book/{book}/{pad n}.md" "duplicate-anchor" ("anchors named twice: " ++ txt repeated ", ")
 return result

def page (n : Nat) (i : Inputs) : M String := pageFor "I" n i
end V1.Views
