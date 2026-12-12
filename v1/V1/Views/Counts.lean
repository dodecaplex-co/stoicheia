import V1.Views.Certificate
import V1.Views.Index

/-! Count markers (gofaster8 lane `counts`, RATCHET M3 item (a)). A count that a shipped text states stands between
`<!-- count:NAME -->` and `<!-- /count -->` on one line, the markers of the generator retired on 20 Nov (R510), which
no program had filled since; `v1 render TREE OUT --release v1 --only counts` writes every one of them from its source,
and `NAME:word` or `NAME:Word` spells the number. README.md's Book I row, between `<!-- scope:I -->` and
`<!-- /scope -->`, is written whole: the summary that heads the book's index and its section of the certificate
(`bookSummary`, then `postulate5Sentence`), its links taken from the edition's root. E13's `counts_render` writes the
same files and compares them with the committed ones, so a hand edit inside a marker or the row is red.

The counts and their sources (the same rules as the kit guard g_counts.sh):
- `axioms`, `tacit-rules`, `postulates`, `vocabulary`: the entries of `Certificate/axioms.lock`'s `[axioms]` (those
  named `Tacit.*`, those named `Postulate*`) and `[vocabulary]`;
- `rules-now-proved`: the table rows of `docs/FORMALIZATION.md`'s "### Rules now proved", one theorem each;
- `overlaps-current`: the rows of the table under `docs/reports/overlaps.md`'s "## Current overlaps";
- `routes-euclid:I`, `routes-modified:I`: the records' route kinds, as `bookSummary` counts them;
- `p5-free:I`: the proved propositions whose axioms (facts.json) do not include Postulate5, as `postulate5Sentence`. -/

namespace V1.Views

/-- The shipped texts whose count markers `--only counts` writes. -/
def countFiles : Array String := #["README.md", "RELEASE-NOTES.md", "docs/FORMALIZATION.md", "docs/briefs/book-I.md",
  "mishnah/intro/I.md", "Certificate/FIELDS.md"]

def countOpen := "<!-- count:"
def countClose := "<!-- /count -->"
def scopeOpen := "<!-- scope:I -->"
def scopeClose := "<!-- /scope -->"

/-- A number in words, as the retired generator spelled it (British: "one hundred and fifty"). -/
partial def countWord (n : Nat) : String :=
  let small := #["zero", "one", "two", "three", "four", "five", "six", "seven", "eight", "nine", "ten", "eleven",
    "twelve", "thirteen", "fourteen", "fifteen", "sixteen", "seventeen", "eighteen", "nineteen"]
  let tens := #["", "", "twenty", "thirty", "forty", "fifty", "sixty", "seventy", "eighty", "ninety"]
  if n < 20 then small[n]!
  else if n < 100 then tens[n / 10]! ++ (if n % 10 == 0 then "" else "-" ++ small[n % 10]!)
  else if n < 1000 then countWord (n / 100) ++ " hundred" ++ (if n % 100 == 0 then "" else " and " ++ countWord (n % 100))
  else toString n

structure Counts where
  axioms : Nat
  tacitRules : Nat
  postulates : Nat
  vocabulary : Nat
  rulesNowProved : Nat
  overlapsCurrent : Nat
  routesEuclid : Nat
  routesModified : Nat
  p5Free : Nat
  deriving Inhabited, Repr

/-- The value a marker's NAME stands for, or none for a name no source counts. -/
def Counts.value? (c : Counts) (name : String) : Option String :=
  let (base, form) :=
    if name.endsWith ":word" then (String.ofList (name.toList.take (name.length - 5)), "word")
    else if name.endsWith ":Word" then (String.ofList (name.toList.take (name.length - 5)), "Word")
    else (name, "")
  let n? : Option Nat := match base with
    | "axioms" => some c.axioms
    | "tacit-rules" => some c.tacitRules
    | "postulates" => some c.postulates
    | "vocabulary" => some c.vocabulary
    | "rules-now-proved" => some c.rulesNowProved
    | "overlaps-current" => some c.overlapsCurrent
    | "routes-euclid:I" => some c.routesEuclid
    | "routes-modified:I" => some c.routesModified
    | "p5-free:I" => some c.p5Free
    | _ => none
  n?.map fun n => if form == "word" then countWord n else if form == "Word" then capitalize (countWord n) else toString n

/-- A heading of level one to three (`#`, `##` or `###`, then a blank or the end of the line). -/
def headingAtMost3 (l : String) : Bool :=
  let hs := l.toList.takeWhile (· == '#')
  !hs.isEmpty && hs.length <= 3 && (match l.toList.drop hs.length with | [] => true | c :: _ => c == ' ' || c == '\t')

/-- The one line equal to `heading` in `ls`, or a refusal naming `path`. -/
def headingAt (path heading : String) (ls : Array String) : M Nat := do
  let at_ := (Array.range ls.size).filter fun k => ls[k]! == heading
  if at_.size != 1 then badAt path "invalid" s!"expected one line \"{heading}\", found {at_.size}"
  return at_[0]!

/-- The first cell of a table row when it is exactly one name in backticks. -/
def backtickedFirstCell (l : String) : Option String :=
  match l.splitOn "|" with
  | "" :: cell :: _ :: _ =>
    let c := trim cell
    let cs := c.toList
    if cs.length > 2 && cs.head? == some '`' && cs.getLast? == some '`' then
      let inner := String.ofList ((cs.drop 1).take (cs.length - 2))
      if inner.toList.any (· == '`') then none else some inner
    else none
  | _ => none

def rulesNowProved (text : String) : M Nat := do
  let p := "docs/FORMALIZATION.md"
  let ls := (text.splitOn "\n").toArray
  let start ← headingAt p "### Rules now proved" ls
  let mut names : Array String := #[]
  for k in [start + 1:ls.size] do
    let l := ls[k]!
    if headingAtMost3 l then break
    if let some name := backtickedFirstCell l then
      if names.contains name then badAt p "invalid" s!"`{name}` is named twice in Rules now proved"
      names := names.push name
  if names.isEmpty then badAt p "invalid" "no rows under Rules now proved"
  return names.size

def overlapsCurrent (text : String) : M Nat := do
  let p := "docs/reports/overlaps.md"
  let ls := (text.splitOn "\n").toArray
  let start ← headingAt p "## Current overlaps" ls
  let mut seen := 0
  let mut rows := 0
  for k in [start + 1:ls.size] do
    let l := ls[k]!
    if l.startsWith "#" then break
    if l.startsWith "|" then
      seen := seen + 1
      if seen == 1 || l.toList.all (fun c => c == '|' || c == '-' || c == ':' || c == ' ' || c == '\t') then continue
      rows := rows + 1
  if rows == 0 then badAt p "invalid" "no rows under Current overlaps"
  return rows

/-- Book I's proved propositions, as the index and the certificate list them. -/
def provedI (i : Inputs) : Array String :=
  ((Array.range 48).map fun n => s!"I.{n+1}").filter fun r => str (jf i.facts r) "status" == "proved"

/-- The route counts `bookSummary` states: reviewed proofs by `[route] kind`, a text Heath brackets apart. -/
def routeCounts (i : Inputs) : Nat × Nat := Id.run do
  let reviewed := (provedI i).filter fun r => truth (jf i.records r)
  let kind := fun (r : String) => str (jf (jf i.records r) "route") "kind"
  let textRefs := reviewed.filter fun r => (i.heathAt "I" (parseRef r).n).bracketed && kind r != "alternative"
  let e := reviewed.filter fun r => kind r == "euclid" && !textRefs.contains r
  let m := reviewed.filter fun r => kind r == "modified" && !textRefs.contains r
  return (e.size, m.size)

/-- README.md's Book I row: the index's summary with links from the edition's root. -/
def readmeRow (i : Inputs) : String :=
  let link := fun (r : String) => s!"[{r}](book/I/{pad (parseRef r).n}.md)"
  let proved := provedI i
  bookSummary "I" i link "" ++ (if proved.size == 48 then " " ++ postulate5Sentence "I" i proved else "")

def loadCounts (i : Inputs) : M Counts := do
  let lock ← loadToml "Certificate/axioms.lock"
  let ax := jp (jf lock "axioms")
  let voc := jp (jf lock "vocabulary")
  if ax.isEmpty || voc.isEmpty then badAt "Certificate/axioms.lock" "invalid" "expected [axioms] and [vocabulary] entries"
  let rules ← rulesNowProved (← readInput "docs/FORMALIZATION.md" false)
  let overlaps ← overlapsCurrent (← readInput "docs/reports/overlaps.md" false)
  let (e, m) := routeCounts i
  let p5 := ((provedI i).filter fun r => !(strs (jf i.facts r) "axioms").contains "Postulate5").size
  return {
    axioms := ax.size, tacitRules := (ax.filter fun (n, _) => n.startsWith "Tacit.").size,
    postulates := (ax.filter fun (n, _) => n.startsWith "Postulate").size, vocabulary := voc.size,
    rulesNowProved := rules, overlapsCurrent := overlaps, routesEuclid := e, routesModified := m, p5Free := p5}

/-- Occurrences of `t` in `s`. -/
def occurrences (s t : String) : Nat := (s.splitOn t).length - 1

/-- `text` (the file `path`) with every count marker written from `c`, and, given `row`, README's Book I row. Refuses
    a marker that is malformed, split over lines, nested, unclosed or of no known count, and a Book I row that is not
    one, inline and closed. Nothing else in the file changes. -/
def fillCounts (path text : String) (c : Counts) (row : Option String) : M String := do
  let mut t := text
  if let some r := row then
    match t.splitOn scopeOpen with
    | [before, after] =>
      match after.splitOn scopeClose with
      | inner :: rest =>
        if rest.isEmpty then badAt path "invalid" "the Book I row (<!-- scope:I -->) is not closed"
        if inner.toList.any (· == '\n') then badAt path "invalid" "the Book I row (<!-- scope:I -->) is not on one line"
        t := before ++ scopeOpen ++ r ++ scopeClose ++ scopeClose.intercalate rest
      | [] => badAt path "invalid" "the Book I row (<!-- scope:I -->) is not closed"
    | _ => badAt path "invalid" s!"expected one Book I row (<!-- scope:I -->), found {occurrences t scopeOpen}"
  let pieces := t.splitOn countOpen
  if occurrences t countClose != pieces.length - 1 || occurrences t "<!-- count" != pieces.length - 1 then
    badAt path "invalid" "a count marker is malformed or unpaired"
  let mut out := pieces.headD ""
  for piece in pieces.drop 1 do
    match piece.splitOn " -->" with
    | name :: afterName :: more =>
      if name.isEmpty || !name.toList.all (fun ch => ch.isAlphanum || ch == ':' || ch == '-') then
        badAt path "invalid" s!"a count marker's name is malformed: {clipName name}"
      let after := " -->".intercalate (afterName :: more)
      match after.splitOn countClose with
      | value :: tail :: tails =>
        if value.toList.any (· == '\n') || occurrences value "<!--" != 0 then
          badAt path "invalid" s!"count marker {name} is split over lines or nested"
        let some v := c.value? name | badAt path "invalid" s!"count marker {name} names no count"
        out := out ++ countOpen ++ name ++ " -->" ++ v ++ countClose ++ countClose.intercalate (tail :: tails)
      | _ => badAt path "invalid" s!"count marker {name} is not closed"
    | _ => badAt path "invalid" "a count marker is not closed"
  return out
where clipName (s : String) : String := String.ofList (s.toList.take 40)

/-- Every count file, written: README.md with its Book I row. Each file is read as it is, never normalized. -/
def countsOutputs : M (Array (String × String)) := do
  let i ← loadInputs none false #["I"] false #["I"] false
  let c ← loadCounts i
  let mut outputs : Array (String × String) := #[]
  for path in countFiles do
    let text ← readInput path false
    outputs := outputs.push (path, ← fillCounts path text c (if path == "README.md" then some (readmeRow i) else none))
  return outputs
end V1.Views
