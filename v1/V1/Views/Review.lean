import V1.Views.Inputs
namespace V1.Views
open Lean

def statusLine (s : String) : String := match s with
 | "proved" => "✅ proved" | "proved-pending" => "☑️ proved, citing propositions still to be proved" | _ => "🚧 stated, the proof to come"
def statusText (s : String) : String := match s with
 | "proved" => "✅ Proved" | "proved-pending" => "☑️ Proved, citing propositions still to be proved" | _ => "🚧 Stated: the statement and Euclid's sentences are in place; the proof is to come"
def statusShort (s : String) : String := if s == "proved" then "✅" else if s == "proved-pending" then "☑️" else "🚧"
def differentPassages (r : Json) : Nat := ((arr r "passage").filter (fun p => str p "kind" == "different")).size
/-- S08 (probe 2, round 2; R655.3): a modified route's departures are not counted, on the page or in the certificate.
    The page names them (its Departures line and Argument row), and no count the renderer can make agrees with them
    all: a record lists its departures as `different` passages, citation departures, further cases and sentences of
    the route note, which may number them itself. The old count took the `different` passages alone: I.30 said "one
    step changed" with three departures, I.11 and I.40 "a step changed" with two. -/
def stepsChanged (_r : Json) (lead : String := "") : String := lead ++ "one or more steps changed"
def whose (bracketed : Bool) : String := if bracketed then "the argument Heath prints" else "Euclid's argument"
def routeWord (r : Json) (bracketed : Bool) : String :=
 let k := str (jf r "route") "kind"
 let word := if k == "alternative" then "different" else if bracketed then "the text's" else "Euclid's"
 word ++ (if k == "modified" then ", " ++ stepsChanged r else "")
def overlapRules (o : Json) : Array String := #[str o "rule"] ++ strs o "also"
def overlapRests (p o : Json) : Array String := (overlapRules o).filter ((strs p "axioms").contains ·)
def overlapSteps (o : Json) : Bool := str o "kind" == "step"
/-- R658.4 (render-r2b): what a `step` overlap supplies on its page: "steps" where the overlap catalogue says
    "Supplies steps" (`catalogueStep` marks the record, as SCHEMA words I.4), else "a step". -/
def stepWord (o : Json) : String := if truth (jf o "steps") then "steps" else "a step"
def overlapWord (o : Json) : String :=
 let rules := overlapRules o
 let kind := if rules.all (·.startsWith "Tacit.") then "tacit rules" else "axioms"
 if rules.size == 1 then s!"one of our {kind}" else s!"{numberWord rules.size} of our {kind} together"
def overlapUse (p o : Json) : String := Id.run do
 let rules := overlapRules o; let used := overlapRests p o
 if used == rules then return "our proof rests on " ++ (if rules.size == 1 then "the rule" else "all these rules")
 if used.isEmpty then return "our proof does not use " ++ (if rules.size == 1 then "the rule" else "any of these rules")
 let names := fun (a : Array String) => a.map fun n => "`" ++ (if n.startsWith "Tacit." then drop n 6 else n) ++ "`"
 let unused := names (rules.filter (!used.contains ·))
 let rest := if unused.size == 1 then "does not use " ++ unused[0]! else if unused.size == 2 then s!"uses neither {unused[0]!} nor {unused[1]!}" else "uses none of " ++ andList unused
 return s!"of these rules, our proof rests on {andList (names used)}{if used.size > 1 then "," else ""} and {rest}"

def statementNames (s : String) : Array String := Id.run do
 let a := Fidelity.chars s
 let mut i := 0; let mut token := ""; let mut tokens := #[]
 while i < a.size do
  let c := a[i]!
  if c == '«' then
   let mut j := i+1
   while j < a.size && a[j]! != '»' do j := j+1
   j := min a.size (j+1)
   token := token ++ Fidelity.slice a i j; i := j; continue
  if c == '"' || Fidelity.ws c || "()[]{},⟨⟩".contains c then tokens := tokens.push token; token := ""
  if c == '"' then
   i := i+1
   while i < a.size && a[i]! != '"' do i := i + (if a[i]! == '\\' then 2 else 1)
  else if !(Fidelity.ws c || "()[]{},⟨⟩".contains c) then token := token ++ String.singleton c
  i := i+1
 tokens := tokens.push token
 return (tokens.filter (!·.isEmpty)).map (lstrip · "@↑¬")

def representationBadge (record entry terms : Json) (companions : Array Json := #[]) : String := Id.run do
 let used := statementNames (str entry "statement")
 let badgeWords := #["Elements.circumference","Elements.standing","Elements.Arc.measure"]
 let mut badges := #[]
 for tag in strs (jf record "representation") "tags" do
  let t := jf terms tag
  if !has t "badge" then continue
  let badge := str t "badge"
  if tag != "angle-measure" then badges := badges.push badge
  else
   let beside := used.contains "Elements.Arc.Congruent"
   if badgeWords.any used.contains then badges := badges.push ((if beside then "and " else "") ++ badge)
   else if beside && companions.any (fun c => (parseRef (str c "ref")).kind == "companion" && badgeWords.any ((statementNames (str c "statement")).contains ·)) then
    badges := badges.push ("with a companion " ++ badge)
 return andList badges

def scopeCell (r : Json) : String :=
 let st := jf r "statement"
 let word := match str st "scope" with | "full" => "whole" | "restricted" => "restricted" | _ => "in part"
 word ++ (if truth (jf st "by_companion") then ", with companions" else "")
def companionWords (r : Json) : String :=
 let names := strs (jf r "statement") "by_companion"
 if names.isEmpty then "" else s!", with its companion{plural names.size} {andList (names.map fun n => "`" ++ n ++ "`")}"
def readingWords (r : Json) : String := let s := str (jf r "statement") "reading"; if s.isEmpty then "" else " for " ++ s

def inLeanLine (p r : Json) (h : Heath) (i : Inputs) : String := Id.run do
 let status := orElse (str p "status") "sketched"
 let head := statusLine status
 if r == .null then return s!"**In Lean:** {head} · not yet reviewed against Euclid's enunciation"
 let st := jf r "statement"; let route := jf r "route"
 let first := match str st "scope" with
  | "full" =>
   let whole := if has st "reading" then "" else if h.bracketed then "as the text states it" else "as Euclid states it"
   let badge := representationBadge r p i.terms (attachedEntries p i.facts)
   head ++ (if whole.isEmpty then "" else ", " ++ whole) ++ companionWords r ++ readingWords r ++ (if badge.isEmpty then "" else ", " ++ badge)
  | "restricted" => s!"{head} for a restricted statement ({clause (str st "short")})"
  | _ => s!"{head} in part: {clause (str st "short")}"
 let mut parts := #[first]
 if status != "sketched" then parts := parts.push (match str route "kind" with
  | "euclid" => whose h.bracketed
  | "modified" => whose h.bracketed ++ ", " ++ stepsChanged r "with "
  | _ => "a different argument")
 if has r "overlap" then
  let ov := jf r "overlap"; let rules := overlapRules ov; let used := overlapRests p ov
  let one := rules.size == 1
  let rule := if one then "the rule" else "the rules"
  let word := overlapWord ov
  let part := if !used.isEmpty && used != rules then
    word ++ (if overlapSteps ov then s!" supply {stepWord ov} of a proof of it" else " already contain it") ++ "; " ++ overlapUse p ov ++ " (see Overlap)"
   else if overlapSteps ov then
    s!"{word} {if one then "supplies" else "supply"} {stepWord ov} of a proof of it, {if used.isEmpty then "though our proof does not use " else "and our proof rests on "}{rule} (see Overlap)"
   else if !used.isEmpty then s!"{word} already {if one then "contains" else "contain"} it (see Overlap)"
   else s!"{word} {if one then "contains" else "contain"} it too, though this proof does not use {if one then "it" else "them"} (see Overlap)"
  parts := parts.push part
 return "**In Lean:** " ++ txt parts " · "

def proofCell (p : Json) (attached : Array Json) (order : Array String) : String := Id.run do
 if p == .null then return statusText "sketched"
 let rank := fun (e : Json) => (order.findIdx? fun x => (parseRef x) == parseRef (str e "ref")).getD order.size
 let attached := attached.qsort fun a b =>
  let x := (parseRef (str a "ref")).kind == "porism"; let y := (parseRef (str b "ref")).kind == "porism"
  if x != y then x else rank a < rank b
 let mut text := statusText (str p "status")
 let mut same := #[]; let mut other := #[]
 for a in attached do
  let r := parseRef (str a "ref"); let link := propLink (str a "ref") r.book
  if r.kind == "porism" then
   if str a "status" == str p "status" then text := text ++ s!", and its porism, {link}"
   else other := other.push s!"; its porism, {link}: {statusText (str a "status")}"
  else if str a "status" == str p "status" then same := same.push s!"`Prop{r.n}.{r.name}` ({link})"
  else other := other.push s!"; its companion `Prop{r.n}.{r.name}`, {link}: {statusText (str a "status")}"
 if !same.isEmpty then text := text ++ s!", and its companion{plural same.size} {andList same}"
 return text ++ txt other ""

def representationText (r terms : Json) : String :=
 let rep := jf r "representation"
 orElse (str rep "note") (txt ((strs rep "tags").filterMap fun t => if str (jf terms t) "kind" == "representation" then some (str (jf terms t) "meaning") else none) " ")

def reviewedText (book : String) (n : Nat) (rv : Json) : String := Id.run do
 let record := s!"[The record](../../review/{book}/{pad n}.toml)"
 if str rv "stage" != "full" || !has rv "read" then
  let what := if str rv "stage" == "full" then "The statement and every passage of the argument were read against Heath's text" else "The statement and the argument were read against Heath's text, for every departure from Euclid"
  return s!"{what}. {record} gives the readings."
 let gate := str rv "gate"
 let pattern := "^(claude|astra) (\\d{1,3}) (CLEAR|NOT CLEAR)(?:, vetoes ([A-Z](?:,[A-Z])*))? \\(cut at ([0-9a-f]{7,40})(?:, read (\\d{1,2} [A-Z][a-z]+ \\d{4}))?\\)$"
 let reads := (gate.splitOn "; ").toArray.map fun part => (part,(rx pattern part)[0]?)
 let families := sorted (reads.map fun (p,m) => m.map (group p · "1") |>.getD "")
 let mut who := "Read whole, against Heath's text, by independent readers"
 let mut verdict := ""
 if families == #["astra","claude"] then
  who := "Read whole, against Heath's text, by two independent readers, one of each model family"
  let failed := reads.filterMap fun (p,m) => m.bind fun m => if group p m "3" == "CLEAR" then none else some (if group p m "1" == "claude" then "Claude" else "Astra")
  verdict := if failed.isEmpty then "both passed it" else andList failed ++ "'s reading did not pass" ++ (if has rv "settled" then ", and the edition's owner settled its finding" else "")
 let here := if jf rv "read_lean" == jf rv "lean" then "on the proof here" else "on an earlier proof file: the proof has changed since"
 return who ++ (if verdict.isEmpty then "" else ": " ++ verdict) ++ s!", {here}. {record} gives the readings."

def fieldTable (book : String) (n : Nat) (p r : Json) (attached : Array Json) (h : Heath) (i : Inputs) : M String := do
 let mut rows := #[("Proof",proofCell p attached (strs (jf r "statement") "companions"))]
 if r == .null then rows := rows.push ("Reviewed","not yet: the statement has not been read against Euclid's enunciation")
 else
  let st := jf r "statement"; let route := jf r "route"
  let whole := if has st "reading" then "" else match str st "scope" with | "full" => "The whole enunciation." | "restricted" => "Restricted." | _ => "In part."
  rows := rows.push ("Statement",txt ((#[whole,str st "note"]).filter (!·.isEmpty)) " ")
  if !(arr st "hypotheses").isEmpty then rows := rows.push ("Extra hypotheses",txt (strs st "hypotheses") "<br>")
  let own := if h.bracketed then "The argument Heath prints" else "Euclid's"
  let arg := match str route "kind" with | "euclid" => own ++ "." | "modified" => own ++ ", " ++ stepsChanged r "with " ++ "." | _ => "A different argument."
  rows := rows.push ("Argument",arg ++ (if has route "note" then " " ++ str route "note" else ""))
  let rep := representationText r i.terms
  if !rep.isEmpty then rows := rows.push ("Representation",rep)
  if has r "overlap" then
   let ov := jf r "overlap"
   let names := (overlapRules ov).map fun rule =>
    let d := jf i.docs rule; let name := "`" ++ rule.replace "Tacit." "" ++ "`"
    if str d "file" == "" then name else s!"[{name}](../../{str d "file"}#L{(jf d "line").compress})"
   let name := andList names
   let mut text := if has ov "note" then name ++ ": " ++ str ov "note" else
    if overlapSteps ov then s!"{name} {if names.size == 1 then "supplies" else "supply"} {stepWord ov} of a proof of this proposition."
    else s!"{name} already {if names.size == 1 then "contains" else "contain"} this proposition."
   let used := overlapRests p ov
   if !used.isEmpty && used != overlapRules ov then text := text ++ " " ++ capitalize (overlapUse p ov) ++ "."
   -- R658.4: the record's equivalent rows, each by its note (the rule as strong as this proposition and others together)
   for e in arr r "equivalent" do
    if has e "note" then text := text ++ " " ++ str e "note"
   if (← optionalText "docs/reports/overlaps.md").isSome then text := text ++ " See [the overlap catalogue](../../docs/reports/overlaps.md)."
   rows := rows.push ("Overlap",text)
  rows := rows.push ("Reviewed",reviewedText book n (jf r "review"))
 return txt (#["| | |","|---|---|"] ++ rows.map fun (k,v) => s!"| {k} | {cell v} |")

def passageWord (k : String) : String := match k with
 | "carried" => "Carried" | "helper" => "Done by a lemma" | "grouped" => "Carried together" | "case" => "A further case" | "given" => "Already given" | "different" => "Argued another way" | _ => "Left in Euclid's words"
/-- R658.4 (render-r2b): the overlap catalogue's word for a page's `step` overlap. `docs/reports/overlaps.md` words
    each overlap a rule supplies in the row whose first cell names the proposition alone (`| [I.4](#i4) |`):
    "Supplies steps" (I.4: each of its four equalities) or "Supplies a step". The page says the same, as SCHEMA words
    I.4 ("supplies steps"): the record's overlap is marked `steps` for "Supplies steps"; a `step` overlap whose row is
    absent or worded otherwise is refused (`overlap-catalogue`). With no catalogue the record stands. Pages only: the
    index and the certificate do not read the catalogue (their edges do not take it). -/
def catalogueStep (book : String) (n : Nat) (r : Json) : M Json := do
 let ov := jf r "overlap"
 if r == .null || !has r "overlap" || !overlapSteps ov then return r
 let some text ← optionalText "docs/reports/overlaps.md" | return r
 let row := (text.splitOn "\n").find? (·.startsWith s!"| [{book}.{n}](")
 let anchor := s!"review/{book}/{pad n}.toml.overlap"
 let some line := row | badAt anchor "overlap-catalogue" s!"docs/reports/overlaps.md has no row for {book}.{n}"
 let kind := ((line.splitOn " | ").toArray)[2]?.getD ""
 if kind.startsWith "Supplies steps" then return put r "overlap" (put ov "steps" (.bool true))
 if !kind.startsWith "Supplies a step" then
  badAt anchor "overlap-catalogue" s!"docs/reports/overlaps.md words {book}.{n}'s overlap otherwise: {kind}"
 return r

def firstWords (at_ proof : String) : String := Id.run do
 let at_ := plain at_
 if at_.toList.getLast?.any (".?!".contains ·) then return at_
 let i := findPos proof at_
 let after := if i < 0 then "" else slice proof (i.toNat+at_.length) (i.toNat+at_.length+1)
 return at_ ++ (if #[".","?","!"].contains after then after else "…")
/-- S09 (probe 2, round 2; R655.3): is position `stop` of `a` inside a quotation, straight or curly? -/
def insideQuotation (a : Array Char) (stop : Nat) : Bool := Id.run do
 let mut straight := false; let mut curly := 0
 for i in [:min stop a.size] do
  let c := a[i]!
  if c == '"' then straight := !straight
  else if c == '“' then curly := curly + 1
  else if c == '”' && curly > 0 then curly := curly - 1
 return straight || curly > 0
/-- The abbreviations of Heath's references that a capital may follow inside one sentence ("Prop. I. 35"). -/
def sentenceAbbreviations : Array String := #["Post.", "Def.", "Prop.", "Por.", "vol.", "pp.", "p.", "cf."]
/-- S09: a candidate break of `note` (". ", "! " or "? " before a capital, a backtick or a quotation mark) ends a
    sentence unless it falls inside a quotation, where Heath's words keep their brackets ("[Post. 4 and C. N. 1]"), or
    after an abbreviation of a reference (`sentenceAbbreviations`, and "C." before "N."). The old splitter broke
    I.14's and I.15's route notes inside "[Post. 4 and C. N. 1]", so their Departures lines began `N. 1]"`. -/
def sentenceEnds (note : String) (m : Fidelity.Match) : Bool := Id.run do
 let a := Fidelity.chars note
 let before := slice note 0 m.start
 let after := drop note m.stop
 let endsWith := fun (w : String) => before.endsWith w && (before.length == w.length || !(Fidelity.ch a (before.length - w.length - 1)).isAlpha)
 return !insideQuotation a m.start && !sentenceAbbreviations.any endsWith && !(endsWith "C." && after.startsWith "N.")
/-- S09's guard: a Route item is whole sentences of its note, so its quotation marks balance; a break inside a
    quotation leaves one open. -/
def quotesBalance (s : String) : Bool :=
 let cs := s.toList
 (cs.filter (· == '"')).length % 2 == 0 && (cs.filter (· == '“')).length == (cs.filter (· == '”')).length
def routeDeparture (note : String) : String := Id.run do
 let note := normalize note
 let ms := (rx "(?<=[.!?])\\s+(?=[A-Z`\"])" note).filter (sentenceEnds note)
 let mut sentences := #[]; let mut pos := 0
 for m in ms do sentences := sentences.push (slice note pos m.start); pos := m.stop
 sentences := sentences.push (drop note pos)
 let first := sentences[0]!
 if hasMatch "\\bone step (added|proved)\\b" first then
  let detail := (sentences.extract 1 sentences.size).find? (hasMatch "\\bLean\\b|\\bproves it\\b" ·) |>.getD ""
  return first ++ (if detail.isEmpty then "" else " " ++ detail)
 if hasMatch "\\b(changed|added|argued|proved)\\b|not carried out" first then return first
 return (sentences.find? (hasMatch "\\bLean\\b|\\bcompanion\\b" ·)).getD first

/-- The Departures line joins its items with "; ". An item that another follows gives up one closing full stop, so
    that a note ending its sentence is not printed ".;" (I.45's and I.48's Representation items were). The last item
    keeps its own stop, and the line ends as it did (`fixes/departures-join-test.lean`, in the private development repository). -/
def joinDepartures (a : Array String) : String :=
 if a.isEmpty then "" else
  txt ((a.pop.map fun s => if s.endsWith "." then String.ofList (s.toList.take (s.length - 1)) else s).push a.back!) "; "

def departuresLine (r terms : Json) (proof : String) : String := Id.run do
 if r == .null then return "**Departures:** not yet reviewed against Euclid's text"
 let mut a := #[]
 for p in arr r "passage" do
  if #["different","unformalized"].contains (str p "kind") then a := a.push s!"{passageWord (str p "kind")}: \"{firstWords (str p "at") proof}\""
 if has r "representation" then a := a.push ("Representation: " ++ representationText r terms)
 let st := jf r "statement"; let route := jf r "route"
 if str st "scope" != "full" then a := a.push ("Statement: " ++ str st "short")
 else if has st "reading" then a := a.push ("Statement: for " ++ str st "reading")
 if str route "kind" != "euclid" then a := a.push ("Route: " ++ routeDeparture (str route "note"))
 return "**Departures:** " ++ orElse (joinDepartures a) "none"

def clauseMap (r : Json) : String := Id.run do
 if !has r "coverage" then return ""
 let mut out := #["**What the Lean proves, clause by clause**",""]
 for (k,label) in #[("checked","Checked in Lean:"),("explains","What the Lean proves toward the clauses it leaves out:"),("text_only","Kept in Euclid's words and the mishnah only:")] do
  let a := strs (jf r "coverage") k
  if !a.isEmpty then
   out := out.push ("- " ++ label)
   out := out ++ a.map fun c => if k == "text_only" then s!"  - \"{c}\"" else "  - " ++ c
 return txt out

def carriedRef (p : Json) (helper : String) : M Ref := do
 for ref in strs p "attached" do
  let r := parseRef ref
  if #[s!"Prop{r.n}.{r.name}",s!"Book{r.book}.Prop{r.n}.{r.name}",s!"Elements.Book{r.book}.Prop{r.n}.{r.name}"].contains helper then return r
 badAt ("facts.json." ++ str p "ref" ++ ".attached") "unknown-carried-helper" helper

def howToRead (p r : Json) (proof : String) : M String := do
 if p == .null || str p "status" == "sketched" then return "Euclid's sentences are the `--` comments, and our own notes are in `/- … -/`. The Lean that will carry each sentence out is still to be written; `sorry` is Lean's word for a step not yet taken."
 let mut how := "Euclid's sentences are the `--` comments, and our own notes are in `/- … -/`; the lines under each sentence are the Lean that carries it out"
 let passages := arr r "passage"; let idles := arr r "idle"
 let left := passages.filter (fun p => str p "kind" == "unformalized")
 if left.size == 1 then how := how ++ s!", except the passage from \"{firstWords (str left[0]! "at") proof}\", which the Lean does not carry out"
 else if !left.isEmpty then how := how ++ s!", except {numberWord left.size} passages the Lean does not carry out"
 how := how ++ "."
 if passages.isEmpty && idles.isEmpty then return how
 let mut marks := (#[("helper","where a lemma does a step Euclid takes for granted"),("grouped","where several sentences share one step"),("case","where the Lean takes a case Euclid's figure leaves aside"),("given","where the statement already gives a step"),("different","where a step is argued another way")].filterMap fun (k,v) => if passages.any (fun p => str p "kind" == k) then some v else none)
 let carried := passages.filter (fun p => str p "kind" == "carried")
 if carried.any (fun q => !has q "helper") then marks := marks.push "where a step needs a word of its own"
 let mut refs := #[]
 for q in carried do
  if has q "helper" then refs := unique (refs.push (← carriedRef p (str q "helper")))
 if !refs.isEmpty then
  let each := #["proposition","porism","companion"].filterMap fun k =>
   let n := (refs.filter (·.kind == k)).size
   if n == 0 then none else some (if n == 1 then "a " ++ k else s!"{numberWord n} {k}s")
  marks := marks.push s!"where {andList each} {if refs.size == 1 then "is proved as a theorem of its own" else "are proved as theorems of their own"}"
 if !idles.isEmpty then marks := marks.push "where a join or a production is drawn for the eye, and the Lean leaves it out"
 if !left.isEmpty then marks := marks.push "where the Lean stops"
 return how ++ s!" The list below marks {andList marks}; the `/- … -/` notes in the listing explain smaller adjustments."

def passageNotes (r : Json) (proof : String) : String := Id.run do
 let passages := arr r "passage"; let idles := arr r "idle"
 if passages.isEmpty && idles.isEmpty then return ""
 let mut items : Array (Int × Nat × String) := #[]
 for q in passages do
  let kind := str q "kind"; let at_ := str q "at"; let helper := str q "helper"
  if kind == "carried" && !has q "note" && !has q "helper" && idles.any (fun i => (normalize at_).startsWith (normalize (str i "at")) || (normalize (str i "at")).startsWith (normalize at_)) then continue
  let word := if helper.isEmpty then passageWord kind else if kind == "helper" then s!"Done by `{helper}`" else if kind == "carried" then s!"Proved separately, as `{helper}`" else s!"{passageWord kind}, by `{helper}`"
  items := items.push (findPos proof (plain at_),0,s!"- **{word}.** \"{firstWords at_ proof}\"{if has q "note" then " " ++ str q "note" else ""}")
 for q in idles do
  let calls := strs q "calls"
  let note := s!"The Lean leaves out {andList calls} here: {if calls.size == 1 then "it does" else "they do"} no work in the proof."
  items := items.push (findPos proof (plain (str q "at")),1,s!"- **Drawn for the eye.** \"{firstWords (str q "at") proof}\" {note}")
 if !idles.isEmpty then items := items.qsort fun a b => a.1 < b.1 || (a.1 == b.1 && a.2.1 < b.2.1)
 return txt (#["**How the Lean follows the text**",""] ++ items.map (·.2.2))
end V1.Views
