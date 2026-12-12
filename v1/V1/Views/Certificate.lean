import V1.Views.Page
namespace V1.Views
open Lean

def bracketedKey (scope : Array String) (i : Inputs) : String :=
 let refs := i.heath.filterMap fun (ref,h) => if scope.contains (parseRef ref).book && h.bracketed then some ref else none
 if refs.isEmpty then "" else s!" Of {andList refs}, which Heath prints in brackets, the three are said of the text's enunciation, which may not be Euclid's."
def companionKey (scope : Array String) (i : Inputs) : String :=
 let refs := (jp i.records).filterMap fun (ref,r) => if scope.contains (parseRef ref).book && truth (jf (jf r "statement") "by_companion") then some ref else none
 let refs := sortRefs refs
 if refs.isEmpty then "" else s!" Of {andList refs} the main theorem alone is narrower than the enunciation: *whole, with companions* says that the whole statement is the main theorem together with the companions the page names."

def sharedStepsExample (i : Inputs) : Option (String × String) := Id.run do
 let users := stepUsers i.facts
 for (book,count) in books do
  for n in [1:count+1] do
   let ref := s!"{book}.{n}"; let p := jf i.facts ref
   if str p "status" != "proved" then continue
   let h := i.heathAt book n
   -- A diagnostic never invents absent Heath. Its example must use present text.
   if h.enunciation.isEmpty then continue
   let (a,b) := splitPorism h
   let bracketed := (heathRefs (a++b) book).props
   if (arr p "shared_steps").any (fun s => (strs users (str s "name")).size >= 2 && (strs s "brings_in").any (!bracketed.contains ·)) then
    return some (ref,(sharedStepsLine (arr p "shared_steps") book "" users).replace "[shared steps](CERTIFICATE.md#shared-steps)" "shared steps")
 return none

def releaseStepExamples (i : Inputs) (scope : Array String) : String := Id.run do
 let sites := jf i.document "shared_steps_through"
 let present := (jp sites).filterMap fun (name,s) => if scope.contains (stepBook s) then some name else none
 let preferred := #["BookI.Prop30.meet", "Rectangle.eq_rect"].filter present.contains
 let names := if preferred.isEmpty then (present.qsort naturalLess).extract 0 2 else preferred
 return andList (scope.filterMap fun book =>
  let shown := names.filter (fun name => stepBook (jf sites name) == book)
  if shown.isEmpty then none else some (andList (shown.map fun name => "`" ++ stepName name book ++ "`") ++ " in Book " ++ book))

def certificateIntro (i : Inputs) (scope : Array String := books.map (·.1)) : M (Array String) := do
 let examples := if i.publishedBooks.isNone then "`Prop30.meet` in Book I or `Rectangle.eq_rect` in Book II"
  else releaseStepExamples i scope
 let mut shared := "<a name=\"shared-steps\"></a>Many Lean proofs call on shared steps: lemmas proved once and used by many proofs" ++ (if examples.isEmpty then "" else ", such as " ++ examples) ++ ". A shared step that rests on a proposition brings it into every proof that calls on the step, which is why the Lean sometimes cites a proposition with no bracket in Heath's text. Each proposition's page names those steps in a line under its table, with the propositions each one brings in"
 if let some (ref,line) := sharedStepsExample i then
  let r := parseRef ref
  shared := shared ++ s!". On [{ref}](book/{r.book}/{pad r.n}.md) it reads: \"{line}\""
 else shared := shared ++ "."
 let lastBook := if i.publishedBooks.isSome then scope.back! else "III"
 if !(jp (jf i.document "shared_step_axioms")).isEmpty then shared := shared ++ s!" [The shared steps](#the-shared-steps), after Book {lastBook}, gives each one with the proofs that call on it, the propositions it brings in and the postulates, definitions and tacit rules it rests on, and the steps reached only through other steps as well."
 let defined := txt ((#[("I", "the right angle and parallels of Book I"), ("II", "Book II's rectangle and square"), ("III", "Book III's equal circles, the same circle, cutting and touching")].filter fun (book,_) => i.publishedBooks.isNone || scope.contains book).map (·.2)) ", "
 let mut gaps := #[]
 for b in scope do
  if (← optionalText s!"docs/reports/gaps-book-{b}.md").isSome then gaps := gaps.push s!"[Book {b}](docs/reports/gaps-book-{b}.md)"
 let catalogues := if gaps.isEmpty then "" else s!", and the steps Euclid takes without a word are gathered, proposition by proposition, in the catalogues for {andList gaps}"
 let defs := (unique ((jp i.facts).flatMap fun (_,p) => (strs p "axioms").filter (·.startsWith "Definition"))).qsort naturalLess
 let assumed := orElse (andList (defs.map fun d => "Def. I." ++ d.replace "Definition" "")) "none"
 let stages := unique ((jp i.records).filterMap fun (_,r) => if r == .null then none else some (str (jf r "review") "stage"))
 let reached := if stages == #["exceptions"] then "which every record has reached" else if stages == #["full"] then "which every record has passed" else "which every record has reached at least"
 let badges := sorted (unique ((jp i.terms).filterMap fun (_,t) => if has t "badge" then some (str t "badge") else none))
 let dagger := if badges.isEmpty then "" else s!" A † marks a statement read {andList badges}, which has no radius in it; the page's Representation row says what follows."
 let bracketed := i.heath.filterMap fun (ref,h) => if scope.contains (parseRef ref).book && h.bracketed then some ref else none
 let mut kinds := #[]
 for (ref,r) in jp i.records do
  if !has i.facts ref then continue
  for q in arr r "passage" do
   if str q "kind" == "carried" && has q "helper" then kinds := unique (kinds.push (← carriedRef (jf i.facts ref) (str q "helper")).kind)
 let separately := orElse (txt ((#["proposition","porism","companion"].filter kinds.contains).map ("a " ++ ·)) " or ") "a porism or a companion"
 -- f1t-certkey (F1-CERT-KEY): the key says what "Through lemmas" counts as `certificateRow` counts it, the keys of
 -- `inherited`, whose walk (`Certificate/Facts.lean`; `direct_axioms` in Certificate/FIELDS.md) stops at every entry
 -- and Common Notion: a shared step counts there for what it reaches itself, not for what it reaches only through a
 -- proposition it brings in (I.19's `Prop5.base`, I.41's `Prop34.bisect`), and its name decides nothing (I.47's
 -- `Prop46.construction`, named after I.46, brings in I.11, I.29, I.30, I.31 and I.34, and counts what it reaches
 -- itself). Heath's p. 83 sentence is `heathP83Quotation`, which the graph quotes too.
 return #["This page keeps three things apart.","", "- **Heath's references.** The column of that name gives the propositions in square brackets in Heath's translation, read from his text. They are Heath's editorial references, not Euclid's words. Of an Arabic version that names the earlier propositions it uses, Heath remarks: \"" ++ heathP83Quotation ++ "\" ([vol. 1, p. 83](https://archive.org/details/thirteenbookseu02heibgoog/page/n103)). So an absent bracket does not mean Euclid gave no reason, and a bracket is Heath's, not a machine-checked reconstruction of the argument.", "- **The Lean's dependencies.** \"Lean cites\" lists the propositions the proof itself calls on, directly or through a [shared step](#shared-steps). The columns \"Postulates\", \"Definitions\", \"C.N.\" and \"Tacit rules (how many)\" count everything beneath the proof, including what those propositions rest on. All of them are computed from the Lean proofs themselves by [`Certificate/Facts.lean`](Certificate/Facts.lean): Lean's `#print axioms` gives exactly which postulates, definitions and tacit rules each proof rests on, and a walk through the same proofs gives the propositions it cites and the Common Notions. The \"C.N.\" column counts citations, not use: it lists a Common Notion when the proof, or something beneath it, names that Notion's lemma in [`CommonNotions.lean`](Elements/Foundations/CommonNotions.lean). A proof that reasons with equals by Lean's own logic, without naming the lemma, does not count it. None of this is typed in by hand. Definitions that Lean defines rather than assumes (" ++ defined ++ ") are not assumptions, and so do not appear: the only definition taken as an axiom is " ++ assumed ++ ". Of the postulates, definitions and tacit rules, \"Own rules (all kinds)\" counts those the proof's own Lean calls, in the proof or a helper written for its proposition, and \"Through lemmas (all kinds)\" those it does not call itself but reaches through a lemma it calls, of [Book Zero](Elements/Figure) or a [shared step](#shared-steps), without passing through a proposition or a Common Notion (a proposition it cites may rest on them too): what a shared step reaches only through a proposition it brings in, which \"Lean cites\" lists, is not counted there, even when the step is named after that proposition, and so a proof may count fewer there than the table of shared steps gives its step; the rest come in only through the propositions it cites or the Common Notions (C.N. 3 and C.N. 5 rest on tacit rules). Each proposition's page lists its tacit rules by name, and marks each one its own Lean calls, or the lemmas it comes in through. One assumption is carried inside a rule, and so `#print axioms` shows only the rule: that the triangle which superposition lays down keeps its sides, its angles and its area, from which I.4 takes each of its four equalities. The certificate names the area: in the column \"Tacit rules (how many)\", the words \"superposition, keeping area\" after the count mark I.4 and every entry whose proof rests on I.4.", "- **The reconstruction of the argument.** What each Lean statement covers of Euclid's enunciation, and whose argument each proof follows, is a reviewer's reading, not the machine's. The columns \"Statement\" and \"Argument\" come from the [review records](review/) ([their schema](review/SCHEMA.md)), each tied to a commit. A record is made in two stages: *for exceptions*, " ++ reached ++ ", where the statement and the argument are read against Heath's text and every departure from Euclid is recorded; and *in full*, where every passage of the argument is classified as well. Each page says how the Lean follows the passages of Euclid's proof" ++ catalogues ++ ".", "", "**How to read the table.** ✅: proved in Lean, and nothing it rests on contains `sorryAx`, Lean's mark of a step left unproved. In \"Statement\", *whole* is the whole enunciation, as Euclid states it; *restricted* adds hypotheses that exclude cases Euclid's words admit; *in part* leaves some clause to Euclid's words." ++ bracketedKey scope i ++ companionKey scope i ++ dagger ++ " In \"Argument\", *Euclid's* is his argument, with the lemmas, groupings and further cases each page notes; *Euclid's, one or more steps changed* is his argument with departures from it, which the page's Argument row names; *different* is another proof altogether; and *the text's* is the argument Heath prints for a proposition he brackets as a later addition (" ++ andList bracketed ++ "). A porism has a row of its own under its proposition, with its own certificate, and a proposition counts as proved only when its porism is too.","", "On each page, the notes under \"How the Lean follows the text\" open with a plain word for their kind: *Done by* a named lemma, for a step Euclid takes for granted; *Carried together*, for sentences one step carries; *A further case*, for a case his figure leaves aside; *Already given*, for a step the statement supplies; *Argued another way*; *Left in Euclid's words*, for a passage with no Lean beneath it; *Carried*, for a step the Lean beneath it carries out, where that needs saying; *Drawn for the eye*, for a straight line Euclid joins or produces that does no work in the proof, which the Lean leaves out; and *Proved separately*, for " ++ separately ++ ".","",shared,""]

def overlapSentences (overlap : Array String) (i : Inputs) (links : Array String → String) (up : String) : String := Id.run do
 let rules := fun r => overlapRules (jf (jf i.records r) "overlap")
 let together := fun (rs : Array String) =>
  let multi := rs.filterMap fun r => if (rules r).size > 1 then some s!"in {r}, {numberWord (rules r).size} of them together" else none
  if multi.isEmpty then "" else " (" ++ txt multi "; " ++ ")"
 let family := if overlap.all (fun r => (rules r).all (·.startsWith "Tacit.")) then "tacit rules" else "axioms"
 let contain := overlap.filter (fun r => !overlapSteps (jf (jf i.records r) "overlap"))
 let step := overlap.filter (!contain.contains ·)
 let usedRules := fun r => overlapRests (jf i.facts r) (jf (jf i.records r) "overlap")
 let rests := overlap.filter (fun r => usedRules r == rules r)
 let partials := overlap.filter (fun r => !(usedRules r).isEmpty && !rests.contains r)
 let mut out := #[]
 let used := contain.filter rests.contains
 if !used.isEmpty then
  let extra := together used
  if used.size == 1 && extra.isEmpty then out := out.push s!"In {links used} one of our {family} already contains the proposition, and our proof rests on it, so the proof retraces Euclid's argument within our rules and does not establish the rule."
  else out := out.push s!"In {andList (used.map fun r => links #[r])} our {family} already contain the proposition{extra}, and our proofs rest on them, so each retraces Euclid's argument within our rules and does not establish them."
 let unused := contain.filter (fun r => (usedRules r).isEmpty)
 if !unused.isEmpty then
  if unused.size == 1 then out := out.push s!"In {links unused} one of our {family} contains the proposition too, but our proof never uses that rule."
  else out := out.push s!"In {andList (unused.map fun r => links #[r])} our {family} contain the propositions too, but our proofs never use those rules."
 let used := step.filter rests.contains
 if !used.isEmpty then
  let extra := together used
  if used.size == 1 && extra.isEmpty then out := out.push s!"In {links used} one of our {family} supplies one or more steps of a proof of the proposition, and our proof rests on it."
  else out := out.push s!"In {andList (used.map fun r => links #[r])} our {family} supply one or more steps of a proof of each proposition{extra}, and our proofs rest on them."
 let unused := step.filter (fun r => (usedRules r).isEmpty)
 if !unused.isEmpty then
  let extra := together unused
  if unused.size == 1 && extra.isEmpty then out := out.push s!"In {links unused} one of our {family} supplies one or more steps of a proof of the proposition, but our proof never uses that rule."
  else out := out.push s!"In {andList (unused.map fun r => links #[r])} our {family} supply one or more steps of a proof of each proposition{extra}, but our proofs never use those rules."
 for r in partials do
  let ov := jf (jf i.records r) "overlap"
  out := out.push s!"In {links #[r]} {overlapWord ov} {if overlapSteps ov then "supply one or more steps of a proof of the proposition" else "already contain the proposition"}; {overlapUse (jf i.facts r) ov}."
 -- R658.4 (render-r2b): a step supplied is worded "one or more steps" here, as the summary does not read the catalogue
 -- (the pages say "steps" or "a step" from it); and each equivalent row is named once, with the propositions whose
 -- records list it (the rule of superposition, as strong as I.4 and I.8 together)
 let mut equivalents : Array (Array String × Array String) := #[]
 for r in overlap do
  for e in arr (jf i.records r) "equivalent" do
   let rs := overlapRules e
   if let some ix := equivalents.findIdx? (·.1 == rs) then equivalents := equivalents.modify ix (fun (a,b) => (a,b.push r))
   else equivalents := equivalents.push (rs,#[r])
 for (rs,refs) in equivalents do
  let kind := if rs.all (·.startsWith "Tacit.") then "tacit rule" else "axiom"
  let names := andList (rs.map fun n => "`" ++ (if n.startsWith "Tacit." then drop n 6 else n) ++ "`")
  let subject := if rs.size == 1 then s!"our {kind} {names} is" else s!"our {kind}s {names} together are"
  let many := refs.size > 1
  out := out.push (s!"Over the other axioms, {subject} exactly as strong as {andList (refs.map fun r => links #[r])}{if many then " together" else ""}: " ++
   s!"{if rs.size == 1 then "it proves" else "they prove"} {if many then "each" else "it"}, and {if many then "they together prove" else "it proves"} {if rs.size == 1 then "it" else "them"}.")
 out := out.push s!"[The overlap catalogue]({up}docs/reports/overlaps.md) gives each."
 return txt out " "

def bookSummary (book : String) (i : Inputs) (link : String → String := entryLink) (up : String := "") : String := Id.run do
 let count := (books.find? (·.1 == book)).map (·.2) |>.getD 0
 let refs := (Array.range count).map fun n => s!"{book}.{n+1}"
 let links := fun (rs : Array String) => txt (rs.map link) ", "
 let proved := refs.filter (fun r => str (jf i.facts r) "status" == "proved")
 let head := if proved.size == count then s!"**All {count} propositions proved in Lean**" else s!"**{proved.size} of {count} propositions proved in Lean**"
 let reviewed := proved.filter (fun r => truth (jf i.records r))
 let scope := fun (s : String) => reviewed.filter (fun r => str (jf (jf i.records r) "statement") "scope" == s)
 let texts := (scope "full").filter fun r => (i.heathAt book (parseRef r).n).bracketed
 let comp := (scope "full").filter fun r => truth (jf (jf (jf i.records r) "statement") "by_companion")
 let many := comp.size > 1 || comp.any (fun r => (strs (jf (jf i.records r) "statement") "by_companion").size > 1)
 let mut text := if comp.isEmpty then "" else s!" ({links comp} with {if comp.size == 1 then "its" else "their"} companion{if many then "s" else ""}, the main theorem alone being narrower)"
 if !texts.isEmpty then text := text ++ s!", or for {links texts} as the text states {if texts.size == 1 then "it" else "them"}"
 for r in scope "full" do
  let reading := str (jf (jf i.records r) "statement") "reading"
  if !reading.isEmpty then text := text ++ s!", or for {links #[r]} for {reading}"
 let states := fun k => s!"{k} as Euclid states {if k == 1 then "it" else "them"}{text}"
 let mut out := #[]
 if reviewed.isEmpty then out := out.push (head ++ ".")
 else if (scope "restricted").isEmpty && (scope "partial").isEmpty then
  out := out.push (head ++ (if reviewed.size == proved.size then s!", every one as Euclid states it{text}." else s!": {states (scope "full").size}."))
 else
  let mut parts := if (scope "full").isEmpty then #[] else #[states (scope "full").size]
  if !(scope "restricted").isEmpty then parts := parts.push s!"{(scope "restricted").size} for a restricted statement ({links (scope "restricted")})"
  if !(scope "partial").isEmpty then parts := parts.push s!"{(scope "partial").size} in part, leaving clauses to Euclid's words ({links (scope "partial")})"
  out := out.push s!"{head}: {andList parts}."
 let unreviewed := proved.filter (!reviewed.contains ·)
 if !unreviewed.isEmpty then out := out.push s!"Not yet reviewed against Euclid's enunciation: {links unreviewed}."
 if !reviewed.isEmpty then
  let textRefs := reviewed.filter fun r => (i.heathAt book (parseRef r).n).bracketed && str (jf (jf i.records r) "route") "kind" != "alternative"
  let changed := fun r => if str (jf (jf i.records r) "route") "kind" == "modified" then ", " ++ stepsChanged (jf i.records r) "with " else ""
  let route := fun k => reviewed.filter (fun r => str (jf (jf i.records r) "route") "kind" == k && !textRefs.contains r)
  if (route "euclid").size == reviewed.size then out := out.push "Every proof follows Euclid's argument, and each page notes where the Lean departs from his sentences."
  else if (route "euclid").size + textRefs.size == reviewed.size then
   let save := andList (textRefs.map fun r => s!"{links #[r]}'s, which follows the argument Heath prints{changed r}")
   out := out.push s!"Every proof follows Euclid's argument save {save}; each page notes where the Lean departs from the text's sentences."
  else
   let k := (route "euclid").size
   let mut parts := #[s!"{k} proof{plural k} follow{if k == 1 then "s" else ""} Euclid's argument"]
   let modified := route "modified"
   if !modified.isEmpty then
    let k := modified.size
    -- S08: no count, as on the pages
    let steps := stepsChanged (jf i.records modified[0]!)
    parts := parts.push s!"{k} follow{if k == 1 then "s" else ""} it with {steps} ({links modified})"
   let alt := route "alternative"
   if !alt.isEmpty then parts := parts.push s!"{alt.size} {if alt.size == 1 then "argues" else "argue"} differently ({links alt})"
   parts := parts ++ textRefs.map (fun r => s!"{links #[r]}'s follows the argument Heath prints{changed r}")
   out := out.push (andList parts ++ "; each page says how.")
  let overlap := reviewed.filter fun r => has (jf i.records r) "overlap"
  if !overlap.isEmpty then out := out.push (overlapSentences overlap i links up)
 return txt out " "

def certificateRow (entry : Json) (link : String) (refs : Refs) (record : Json) (h : Heath) (terms : Json) : String := Id.run do
 let status := statusShort (str entry "status")
 let statement := if record == .null then "" else scopeCell record ++ (if (representationBadge record entry terms).isEmpty then "" else "†")
 let argument := if record == .null || entry == .null then "" else routeWord record h.bracketed
 let heathCell := txt refs.props ", "
 if entry == .null || str entry "status" == "sketched" then return s!"| {status} | {link} | {statement} | {argument} | {heathCell} | | | | | | | |"
 let (posts,defs,tacit,_) := axiomGroups entry
 let cns := txt ((sorted (unique (strs entry "common_notions"))).map (·.replace "C.N. " "")) ", "
 let cites := txt (sortRefs (strs entry "cites")) ", "
 let kept := if keepsArea entry then "; `Tacit.superposition` (superposition, keeping area)" else ""
 return s!"| {status} | {link} | {statement} | {argument} | {heathCell} | {cites} | {romanList posts "Postulate"} | {definitionList defs} | {cns} | {tacit.size}{kept} | {(arr entry "own_axioms").size} | {(jp (jf entry "inherited")).size} |"

def postulate5Bullet (book : String) (proved entries : Array Json) (count : Nat) : String := Id.run do
 let noP5 := proved.filter (fun p => !(strs p "axioms").contains "Postulate5")
 let withP5 := proved.filter (fun p => (strs p "axioms").contains "Postulate5")
 let proofs := fun k => if k == 1 then "the proof of 1 proposition" else s!"the proofs of {k} propositions"
 let does := fun k => if k == 1 then "does" else "do"
 let mut p5 := if proved.isEmpty then s!"No proposition of Book {book} is proved yet."
  else if withP5.isEmpty then s!"{capitalize (proofs noP5.size)} {does noP5.size} not use it" ++ (if proved.size == count then "; no proof does." else ", and no proof does yet.")
  else if noP5.isEmpty then "Every proof uses it" ++ (if proved.size == count then "." else " so far.")
  else s!"{capitalize (proofs noP5.size)} {does noP5.size} not use it, and {proofs withP5.size} {does withP5.size}, the first being {str withP5[0]! "ref"}'s."
 for e in entries do
  let parent := entries.find? (fun p => str p "ref" == str e "of")
  if let some p := parent then
   if (strs e "axioms").contains "Postulate5" && !(strs p "axioms").contains "Postulate5" then p5 := p5 ++ s!" The proof of {str e "ref"} uses it, though {str p "ref"}'s does not."
 return s!"- **Postulate 5**: {p5} " ++ (if book == "I" then "Euclid holds it back until I.29." else s!"Book {book} comes after I.29, where Euclid first calls on it, so any of its proofs may.")

def placementNote (facts : Json) : Option String := Id.run do
 let p := jf facts "III.24"
 let some step := (arr p "shared_steps").find? (fun s => str s "name" == "BookIII.placement") | return none
 let mut note := " Euclid's III.24 applies one segment to another, and so does our proof of it, by `placement`"
 let cited := (strs step "brings_in").map (jf facts ·)
 if !(strs p "direct_axioms").contains "Tacit.superposition" && cited.any (fun c => (strs c "axioms").contains "Tacit.superposition") then
  let callers := cited.filterMap fun c => if (strs c "direct_axioms").contains "Tacit.superposition" then some (str c "ref") else none
  note := note ++ ", which uses superposition only through the propositions it cites"
  if !callers.isEmpty then note := note ++ ", " ++ andList callers ++ " among them"
 return some (note ++ ".")
def superpositionBullet (book : String) (sup : Array String) (complete : Bool) (facts : Json) : String :=
 let text := if sup == #["I.4","I.8"] then "called on by I.4 and I.8 only, as in Euclid."
  else if sup.isEmpty then s!"no proof in Book {book} calls on it{if complete then "" else " yet"}; in this project only I.4 and I.8 do."
  else "called on by " ++ andList sup ++ "."
 let note := if book == "III" then (placementNote facts).getD " Euclid's III.24 applies one segment to another, and our proof of it compares the radii instead." else ""
 "- **Superposition**: " ++ text ++ note

def sharedStepsSection (i : Inputs) : M (Array String) := do
 let mut steps := obj #[]
 for (_,e) in jp i.facts do
  for s in arr e "shared_steps" do
   if !has steps (str s "name") then steps := put steps (str s "name") s
 let mut axioms := jf i.document "shared_step_axioms"
 for (name,t) in jp (jf i.document "shared_steps_through") do
  if !has steps name then
   steps := put steps name (put t "name" (.str name))
   if !has axioms name then axioms := put axioms name (jf t "axioms")
 if (jp steps).isEmpty then return #[]
 let users := i.sharedUsers.getD (stepUsers i.facts)
 let mut callersOf := obj #[]
 for (caller,called) in jp (jf i.document "step_calls") do
  for name in jss called do callersOf := put callersOf name (toJson (unique ((strs callersOf name).push caller)))
 let mut errors := #[]
 for (name,_) in jp steps do
  if !has axioms name then errors := errors.push {anchor := "facts.json.shared_step_axioms." ++ name,condition := "missing",message := "rerun Certificate/Facts.lean"}
 if !errors.isEmpty then throw errors
 -- S12 (probe 2, round 2; R655.3): the key says what a blank Called by means as `Certificate/Facts.lean` makes it: a
 -- lemma under a proposition's name is its own Lean (`sharedSteps` walks through its `home`), so `Prop46.construction`,
 -- inside I.46's proof, has a row (I.47 reaches it) and no caller, and `Prop45.whole`, called by I.45's companion, none
 -- The early whole-book read (item 4.6) found no row for `Prop1.construction` or `Prop11.construction`, which other
 -- proofs reach. `Certificate/Facts.lean` makes a call of either a call of I.1 or I.11 (`directDeps`, `sharedSteps`;
 -- FIELDS.md, `cites`), never a shared step, so neither has a row: the key says so (fixes/earlyfix-test.lean).
 let mut out := #["## The shared steps","","Each shared step that any proof calls on, once, under the book whose files prove it: the propositions it brings into every proof that calls on it, the entries whose proofs call on it directly (propositions, porisms and companions, of any book), the shared steps that call on it, through which more entries reach it, and the postulates, definitions and tacit rules beneath the step itself, by `#print axioms`, counting those of the propositions it brings in. Only a lemma that brings in at least one proposition, porism or companion has a row: lemmas that rest only on postulates, definitions, tacit rules or Common Notions (such as Book Zero lemmas) have no row here. A lemma named under a proposition, such as one written for its proof, is that proposition's own Lean, and its porism's and companions': it is never their shared step, so none of them is under its Called by, and it has a row only when another proof reaches it and it brings in a proposition, porism or companion. Two such lemmas never have a row: `Prop1.construction` and `Prop11.construction`, which keep the statements I.1 and I.11 had until 5 December 2026, each with a given point on whose side it puts the triangle or the perpendicular. A call of either from outside its proposition is a call of that proposition: the proof or step that makes it cites I.1 or I.11, as I.9 cites I.1 and `Prop46.construction` brings in I.11, and what the lemma rests on comes in through that proposition; a Lean user calling either can read the rows for [I.1](book/I/01.md) and [I.11](book/I/11.md) above for what it rests on. A step that no proof calls on as a shared step, only other steps, has a row too, with no entry under Called by. [`Certificate/Facts.lean`](Certificate/Facts.lean) computes them all from the Lean, as it does the rows above.",""]
 for book in (i.publishedBooks.getD (books.map (·.1))).push "" do
  let names := (jp steps).filterMap fun (name,s) => if stepBook s == book then some name else none
  if names.isEmpty then continue
  out := out ++ #[if book.isEmpty then "### Outside the books" else "### Book " ++ book,"","| Step | Brings in | Called by | Through | Postulates | Definitions | Tacit rules (how many) |","|---|---|---|---|---|---|---|"]
  for name in names.qsort (fun a b => naturalLess (stepName a book) (stepName b book)) do
   let s := jf steps name; let axs := strs axioms name
   let posts := axs.filter (·.startsWith "Postulate"); let defs := axs.filter (·.startsWith "Definition"); let tacit := axs.filter (·.startsWith "Tacit.")
   let kept := if axs.contains "Tacit.superposition" then "; `Tacit.superposition` (superposition, keeping area)" else ""
   let callers := txt ((sortRefs (strs users name)).map fun ref =>
    if (i.publishedBooks.getD (books.map (·.1))).contains (parseRef ref).book then entryLink ref else ref) ", "
   let via := txt (((strs callersOf name).qsort naturalLess).map fun c => "`" ++ stepName c book ++ "`") ", "
   out := out.push s!"| [`{stepName name book}`]({str s "file"}#L{(jf s "line").compress}) | {txt (sortRefs (strs s "brings_in")) ", "} | {callers} | {via} | {romanList posts "Postulate"} | {definitionList defs} | {tacit.size}{kept} |"
  out := out.push ""
 return out

def certificateBook (book : String) (i : Inputs) : M (Array String) := do
 let count := (books.find? (·.1 == book)).map (·.2) |>.getD 0
 let props := (Array.range count).map (fun n => jf i.facts s!"{book}.{n+1}")
 let proved := props.filter (fun p => str p "status" == "proved")
 let entries := props.filter (· != .null) ++ props.flatMap (attachedEntries · i.facts)
 let sup := entries.filterMap fun p => if (strs p "direct_axioms").contains "Tacit.superposition" then some (str p "ref") else none
 let mut out := #["## Book " ++ book,"",bookSummary book i,"",if proved.size == count then "What the proofs show:" else "What the proofs show so far:","",postulate5Bullet book proved entries count,superpositionBullet book sup (proved.size == count) i.facts,"","| | Prop | Statement | Argument | Heath's references | Lean cites | Postulates | Definitions | C.N. | Tacit rules (how many) | Own rules (all kinds) | Through lemmas (all kinds) |","|---|---|---|---|---|---|---|---|---|---|---|---|"]
 for n in [1:count+1] do
  let p := props[n-1]!; let ref := s!"{book}.{n}"; let h := i.heathAt book n
  if h.enunciation.isEmpty then badAt s!"heath/{book}/{pad n}.md" "missing" "required aggregate Heath"
  let (own,por) := splitPorism h
  out := out.push (certificateRow p (entryLink ref) (heathRefs own book) (jf i.records ref) h i.terms)
  for a in attachedEntries p i.facts do
   let r := parseRef (str a "ref")
   out := out.push (certificateRow a ("&emsp;" ++ entryLink r.label) (heathRefs (if r.kind == "porism" then por else #[]) book) .null h i.terms)
 return out.push ""

def certificate (i : Inputs) : M String := do
 let scope := i.publishedBooks.getD (books.map (·.1))
 let mut out := #[certificateAttributionLine ++ "\n","# Certificate",""] ++ (← certificateIntro i scope)
 for book in scope do out := out ++ (← certificateBook book i)
 out := out ++ (← sharedStepsSection i) ++ #[commonNotionsTail,""]
 return txt out
end V1.Views
