import V1.Views.Certificate
namespace V1.Views
open Lean

/- The reference's front matter dictionary, transcribed without wording changes. -/
def frontLean : Array (String × String × Nat × String) := #[
 ("I","Definitions",1,"`Point`"),
 ("I","Definitions",2,"none for a line in general, curved or straight: `Line` is the straight line of Def. I.4, and the curved lines are the circumference of a `Circle` (`OnCircle`) and its arcs (`Arc`, Def. III.6)"),
 ("I","Definitions",3,"none for a line in general: `Line`, the straight line of Def. I.4, is whole and without ends, and a finite straight line AB is given by its ends, the points A and B"),
 ("I","Definitions",4,"`Line`"),
 ("I","Definitions",5,"none"),
 ("I","Definitions",6,"none"),
 ("I","Definitions",7,"none"),
 ("I","Definitions",8,"`∠ A B C`, the rectilineal angle of Def. I.9, and `MixedAngle`, an angle contained by a straight line and a circumference (Def. III.7; III.16, III.31); no Lean word is every plane angle"),
 ("I","Definitions",9,"`∠ A B C`"),
 ("I","Definitions",10,"`IsRightAngle`, with Postulate 4"),
 ("I","Definitions",11,"`IsObtuse`"),
 ("I","Definitions",12,"`IsAcute`"),
 ("I","Definitions",13,"`Figures.Outline.Boundary`, the boundary of a figure given by its outline, its contours outer and inner, in the proofs for I.45 and II.14; no Lean word is the boundary of anything"),
 ("I","Definitions",14,"`Figures.Outline`, a figure contained by straight lines, with one boundary or more, and `Apart`, one given with triangles that lie apart (I.45, II.14); of figures with a curved boundary, `Circle`, and a segment by its arc (`Arc`, Def. III.6); no Lean word is every figure"),
 ("I","Definitions",15,"`Definition15` (an axiom: radii are equal)"),
 ("I","Definitions",16,"`Centre`"),
 ("I","Definitions",17,"a straight line AD with the centre E between its ends on the circle: `Between A E D`, with `Centre E ABCD`, `OnCircle A ABCD`, `OnCircle D ABCD` (III.15); that it bisects the circle is said of the circumference, each side two right angles (`BookIII.Circumference.semicircle`). Book I uses the word of a parallelogram (I.34): its diameter AC cuts the parallelogram ABCD into two triangles, whose areas together are `quadArea A B C D`"),
 ("I","Definitions",18,"a segment (Def. III.6) on a diameter, `Arc.Semicircle`: its centre on the straight line of its base (\"III.25 kind\"); in III.31 the base BC passes through E (`Between B E C`), the circle's centre, which Euclid calls the semicircle's too; the semicircle's circumference is two right angles (`BookIII.Circumference.semicircle`)"),
 ("I","Definitions",19,"`Figures.Outline`, a figure given by its straight sides, and `Rectilineal` and `Apart`, one given with the triangles it is cut into (I.45, II.14); trilateral, `Triangle`; quadrilateral and multilateral, no word of their own: each is a `Figures.Outline`, and `quadArea A B C D` measures a four-sided figure by its two triangles"),
 ("I","Definitions",20,"`Equilateral`; isosceles, none: no statement or proof needs it, for I.5 and I.6 say that the two sides are equal; scalene, none"),
 ("I","Definitions",21,"a right-angled triangle, none: no statement or proof needs it, for I.47 says that the angle BAC is right; an obtuse-angled triangle is a `Triangle` with an `IsObtuse` angle (II.12); of an acute-angled triangle, II.13 asks `IsAcute` only of the two angles at the ends of the side on which the perpendicular falls"),
 ("I","Definitions",22,"`Square`: equal sides and four angles each equal to ∟, the straight line of each side having the other two corners on one side of it (`Square.iff_figure`), and I.47 and I.48 ask nothing more of their squares; oblong, `Rectangle` (Def. II.1), which counts a square too; rhombus, none; rhomboid, `Parallelogram` (I.34), which counts the others too; a trapezium, by its area alone (I.35): `quadArea A B C D`, the areas together of the two triangles its diameter AC cuts it into"),
 ("I","Definitions",23,"`Parallel`"),
 ("I","Postulates",1,"`Postulate1`"),
 ("I","Postulates",2,"`Postulate2`; ours also takes the new point clear of any finite list of points already in the figure, which Euclid's words do not say"),
 ("I","Postulates",3,"`Postulate3`"),
 ("I","Postulates",4,"`Postulate4`"),
 ("I","Postulates",5,"`Postulate5`"),
 ("I","Common Notions",1,"`CommonNotion1` (a theorem)"),
 ("I","Common Notions",2,"`CommonNotion2` (a theorem)"),
 ("I","Common Notions",3,"`CommonNotion3` (a theorem)"),
 ("I","Common Notions",4,"`CommonNotion4` (a theorem, but only as the substitution of equals); the working content of the notion, that what coincides is equal, is assumed in the rule of superposition (`Tacit.superposition`, used in I.4 and I.8). The [7] is Heath's print, not an interpolation bracket"),
 ("I","Common Notions",5,"`CommonNotion5` (a theorem). The [8] is Heath's print, not an interpolation bracket"),
 ("II","Definitions",1,"`Rectangle`; `rect A B C D`, the rectangle contained by AB, CD; `sq A B`, the square on AB"),
 ("II","Definitions",2,"the sum of its three parallelograms (`Parallelogram.about_diameter`)"),
 ("III","Definitions",1,"`EqualCircles`: a radius of the one is equal to a radius of the other"),
 ("III","Definitions",2,"`Touches A B α`: the straight line AB meets the circle and does not cut it"),
 ("III","Definitions",3,"`CirclesTouchAt α β C`: the circles meet at C, they are two circles, and they do not cut one another at C (`CirclesCutAt α β C`: each crosses the other there); `TouchesInternallyAt α β C`: they meet at C, they are two circles, and near C no point of β falls outside α; `TouchesExternallyAt α β C`: they meet at C, they are two circles, and near C no point is within both. Each is read at the point of contact, as Heath prefers; what Euclid reads of the whole circles is proved (`Elements/BookIII/Touching.lean`, III.11 to III.13 and their companions)"),
 ("III","Definitions",4,"`‖E F‖ = ‖E G‖`, for the perpendiculars EF, EG from the centre E (III.14)"),
 ("III","Definitions",5,"`‖E H‖ < ‖E K‖`, for the perpendiculars EH, EK from the centre E (III.15)"),
 ("III","Definitions",6,"a circle, a straight line AB in it, and a point E of the circumference on one side: the segment AEB"),
 ("III","Definitions",7,"none: a mixed angle, of a straight line and a curve; III.16 and III.31 speak of it, and their Lean states the straight-line facts Euclid proves them by"),
 ("III","Definitions",8,"`∠ A E B`, for a point E on the circumference of the segment"),
 ("III","Definitions",9,"`standing α B A C`, the circumference on which the angle BAC stands; the circumference BKC is `circumference α B K C`; each measured as twice the angle that stands on it at the circumference"),
 ("III","Definitions",10,"none: no proposition of Book III uses a sector"),
 ("III","Definitions",11,"`∠ A E B = ∠ C F D`: equal angles in the segments AEB, CFD")]

def frontLeanAt (book sectionName : String) (n : Nat) : String :=
 (frontLean.find? fun (b,s,k,_) => b == book && s == sectionName && k == n).map (fun (_,_,_,t) => t) |>.getD ""

/-- The reference's content-dependent replacement map, including choices for
    front matter of later books. It consumes the full facts document. -/
def contentWording (document : Json) : Array (String × String) := Id.run do
 let words := jf document "vocabulary"
 let entries := arr document "propositions"
 let facts := obj (entries.map fun p => (str p "ref",p))
 let stated := fun (refs : Array String) => refs.all (has facts)
 let companionOf := fun (refs : Array String) => refs.all fun r => entries.any (fun e => str e "kind" == "companion" && str e "of" == r)
 let definitions := frontLeanAt "III" "Definitions"
 let choices := #[
  (has words "MixedAngle.ofSegment" && companionOf #["III.16","III.31"], definitions 7,
   "`MixedAngle.ofSegment A B α S`: the angle of the segment on S's side of AB, read as the region it opens near A; the companions of III.16 and III.31 compare it there with rectilineal angles placed along AB on that side"),
  (#["Arc","InSegment","OnArc","Arc.Congruent"].all (has words) && stated #["III.24","III.26","III.28"], definitions 6,
   "`Arc`: a circle, the ends A, B of a straight line in it, and a point E naming its side, the segment AEB; its points, `InSegment`, and its circumference's, `OnArc`; segments that coincide, `Arc.Congruent` (III.24, III.26, III.28)"),
  (#["Arc","Arc.measure"].all (has words), definitions 9,
   "`standing α B A C`, the circumference on which the angle BAC stands; the circumference BKC is `circumference α B K C`, and an arc's is `Arc.measure`; each measured as twice the angle that stands on it at the circumference"),
  (has words "Foot" && stated #["III.14","III.14 general"], definitions 4,
   "`‖E F‖ = ‖E G‖`, for the perpendiculars EF, EG from the centre E (III.14); `Foot E A B F`: F is the foot of the perpendicular from E to AB, or E itself when AB passes through E, so that a diameter is at no distance (III.14 general)"),
  (has words "Foot" && stated #["III.15","III.15 nearer"], definitions 5,
   "`‖E H‖ < ‖E K‖`, for the perpendiculars EH, EK from the centre E (III.15), or for the feet H, K, `Foot` (III.15 nearer)")]
 let mut out := choices.filterMap fun (present,old,new) => if present then some (old,new) else none
 if let some note := placementNote facts then
  out := out.push (" Euclid's III.24 applies one segment to another, and our proof of it compares the radii instead.",note)
 return out

def replaceContentWording (document : Json) (text : String) : String :=
 (contentWording document).find? (·.1 == text) |>.map (·.2) |>.getD text

/-- String.splitlines, including the non-CR/LF boundaries used by the reference. -/
def textLines (text : String) : Array String := Id.run do
 let a := Fidelity.chars text
 let mut out := #[]
 let mut start := 0
 let mut pos := 0
 while pos < a.size do
  if (#[10,11,12,13,28,29,30,133,8232,8233] : Array Nat).contains a[pos]!.toNat then
   out := out.push (slice text start pos)
   pos := pos + (if a[pos]! == '\r' && a[pos+1]? == some '\n' then 2 else 1)
   start := pos
  else pos := pos+1
 if start < a.size then out := out.push (drop text start)
 return out

def frontSections (book : String) : M (Array String) := do
 let path := s!"heath/{book}/front.md"
 let text := rxSub "<!--.*?-->" (fun _ => "") (← readInput path) 16
 let sections := (textLines text).filterMap fun line => if line.startsWith "## " then some (trim (drop line 3)) else none
 if sections.isEmpty || sections.any String.isEmpty then badAt path "truncated" "expected front-matter sections"
 return sections

def inWords (names : Array String) : String := andList (names.map String.toLower)

def bookIntro (book : String) : M String := do
 let text ← optionalText s!"mishnah/intro/{book}.md"
 return withoutMarkers (trim (text.getD ""))

def refRanges (refs : Array String) : String := Id.run do
 let mut runs : Array (String × Nat × Nat) := #[]
 for ref in refs do
  let r := parseRef ref
  if let some (b,lo,hi) := runs.back? then
   if b == r.book && hi+1 == r.n then
    runs := runs.set! (runs.size-1) (b,lo,r.n)
    continue
  runs := runs.push (r.book,r.n,r.n)
 return andList (runs.map fun (b,lo,hi) => if lo == hi then s!"{b}.{lo}" else s!"{b}.{lo}–{b}.{hi}")

def postulate5Sentence (book : String) (i : Inputs) (proved : Array String) : String := Id.run do
 let without := proved.filter fun r => !(strs (jf i.facts r) "axioms").contains "Postulate5"
 let using_ := proved.filter (!without.contains ·)
 let direct := using_.filter fun r => (strs (jf i.facts r) "direct_axioms").contains "Postulate5"
 let count := (books.find? (·.1 == book)).map (·.2) |>.getD 0
 let heathFirst := ((Array.range count).map fun n => s!"{book}.{n+1}").find? fun ref =>
  let h := i.heathAt book (parseRef ref).n
  let (a,b) := splitPorism h
  (heathRefs (a++b) book).posts.contains "5"
 if using_.isEmpty then return "None of the proofs uses the parallel postulate."
 if without.isEmpty then
  if !direct.isEmpty then
   let where_ := if direct[0]? == heathFirst then ", where Euclid calls on it," else ""
   let rest := if direct.size == 1 then "the others through" else "the rest through"
   return s!"Every proof uses the parallel postulate: {andList direct}'s directly{where_} and {rest} the propositions they cite."
  return "Every proof uses the parallel postulate, through the propositions it cites."
 let first := using_[0]!
 let just := if some first == heathFirst then ", just where Euclid first calls on it" else ""
 return s!"Our proofs of {without.size} propositions do not use the parallel postulate: {refRanges without}. The first proof that does is {first}'s{just}."

def index (book : String) (count : Nat) (i : Inputs) : M String := do
 let sections ← frontSections book
 let mut start := s!"Start with the [{inWords sections}](front.md)."
 if ← guarded s!"docs/reports/gaps-book-{book}.md" true then
  start := start ++ s!" What Euclid takes for granted along the way is gathered in [a catalogue](../../docs/reports/gaps-book-{book}.md)."
 let statuses := unique ((Array.range count).map fun n => orElse (str (jf i.facts s!"{book}.{n+1}") "status") "sketched")
 let legend := txt ((#[("proved","proved"),("proved-pending","proved, citing propositions still to be proved"),("sketched","stated")]).filterMap fun (s,t) =>
  if statuses.contains s then some (statusShort s ++ " " ++ t) else none) " · "
 let link := fun r => s!"[{r}]({pad (parseRef r).n}.md)"
 let mut summary := bookSummary book i link "../../"
 let bookCount := (books.find? (·.1 == book)).map (·.2) |>.getD 0
 let proved := ((Array.range bookCount).map fun n => s!"{book}.{n+1}").filter (fun r => str (jf i.facts r) "status" == "proved")
 if proved.size == bookCount then summary := summary ++ " " ++ postulate5Sentence book i proved
 let mut out := #[generated,s!"# Book {book}","",summary,"",
  s!"Key to the table: {legend}. The Lean statement is *whole*, as Euclid states it; *restricted*, with hypotheses that leave out cases his words admit; or *in part*, leaving a clause to his words.{bracketedKey #[book] i}{companionKey #[book] i} Each page says how.",""]
 let intro ← bookIntro book
 if !intro.isEmpty then out := out ++ #[intro,"","## The propositions",""]
 out := out ++ #[start,"","Books and papers to read alongside, from Proclus to Lean, are gathered by theme in [the reading list](../../docs/reading.md).", "",
  "| | Proposition | Lean statement | |", "|---|---|---|---|"]
 for n in [1:count+1] do
  let p := jf i.facts s!"{book}.{n}"
  let status := orElse (str p "status") "sketched"
  let record := jf i.records s!"{book}.{n}"
  let scope := if record == .null then "" else scopeCell record
  let enunciation := (i.heathAt book n).enunciation
  let short := if enunciation.length < 110 then enunciation else
   let words := (slice enunciation 0 107).splitOn " "
   (if words.length > 1 then txt words.toArray.pop " " else words.headD "") ++ "…"
  out := out.push s!"| {statusShort status} | [{book}.{n}]({pad n}.md) **{(titles book)[n-1]!}** | {scope} | {short} |"
 return txt out ++ "\n"

def front (book : String) (document : Json) : M String := do
 let path := s!"heath/{book}/front.md"
 let raw ← readInput path
 let lead := trim raw
 let some sourceMatch := (rx "^<!--.*?-->" lead 16)[0]? | badAt path "truncated" "expected source header"
 let source := trim (slice lead 4 (sourceMatch.stop-3))
 if source.isEmpty then badAt path "truncated" "empty source header"
 let text := rxSub "<!--.*?-->" (fun _ => "") raw 16
 let sections ← frontSections book
 let mut out := #[generated,s!"[Book {book}](index.md)","",s!"# Book {book}: {txt sections ", "}","",
  "Euclid's words on the left, the Lean that stands for them on the right. Words with no Lean partner are never used in a Lean proof.",""]
 let mut sectionName : Option String := none
 for line in textLines text do
  if line.startsWith "## " then
   let s := trim (drop line 3)
   sectionName := some s
   out := out ++ #["",s!"## {s}","","| | Euclid | Lean |","|---|---|---|"]
  else if hasMatch "^(?:\\[\\d+\\] )?\\d+\\. " line && sectionName.isSome then
   let parts := line.splitOn ". "
   let num := parts.headD ""
   let rest := txt (parts.toArray.extract 1 parts.length) ". "
   let n := (num.splitOn " ").getLast! |>.toNat?.getD 0
   let lean := replaceContentWording document (frontLeanAt book sectionName.get! n)
   out := out.push s!"| {num} | {rest} | {lean} |"
  else if !(trim line).isEmpty && sectionName.isSome && !line.startsWith "#" then
   let intro := #[trim line,""]
   let header := #["| | Euclid | Lean |","|---|---|---|"]
   if out.extract (out.size-2) out.size == header then out := out.extract 0 (out.size-2) ++ intro ++ header
   else if out.back!.startsWith "|" then out := out ++ #[""] ++ intro ++ header
   else out := out ++ #[""] ++ intro
 out := out ++ #["","---","",euclidsText source,""]
 return txt out

def indexOutputs : M (Array (String × String)) := do
 let i ← loadInputs none false #["I"] false #["I"] false
 return #[("book/I/index.md", ← index "I" 48 i), ("book/I/front.md", ← front "I" i.document)]
end V1.Views
