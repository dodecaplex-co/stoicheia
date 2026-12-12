/-!
# Links B-22 accepts by name (the owner's ruling of 3 Dec 2026)

`no_private_history` (B-22, `V1/Controls/B22.lean`) reports every relative link of the published cut whose target is
not a file or folder of the cut (`private_path`). The owner ruled (`ruling` below, 3 Dec 2026, "yes to all": accept the 51 Book II
and III Heath links by name for this release) that the links below are accepted, one by one, with the reason that the
Heath pages for Books II and III ship with those books: each is a doc-comment line of a Book II or Book III proof
(`Euclid's text, in Heath's translation: [...](../../heath/II/NN.md)`), and the Book I edition ships `heath/I/**` only
(`v1/book-I-include.txt`). This file is data, as `V1/CarryList.lean` is: a row is (the cut file holding the link, the
link exactly as written, the cut path it names). B-22 prints each accepted link by name (`ACCEPTED ...`) and fails
closed: a link not listed here is still `private_path`; a row whose link the judged cut no longer holds unresolved
(the link gone from its file, or its target now in the cut) is `accepted_stale`; a row that is not a Book II/III proof
linking its own Heath page is the list's error (`input_malformed:checker/V1/PublishAccepted.lean`). Lines at 3 Dec 2026
(main b1726086818, the doc-comment line of each file) are noted for the reader; B-22 matches the file and the link text.
-/

namespace V1.PublishAccepted

structure Row where
  source : String
  link : String
  target : String
  deriving Repr, BEq, Inhabited

/-- The owner's ruling for every row. -/
def ruling : String := "R848.5"

/-- The reason of record for every row. -/
def reason : String := "Heath pages for Books II and III ship with those books"

/-- The 51 accepted links: 14 from Book II (Prop01-Prop14), 37 from Book III (Prop01-Prop37). -/
def rows : Array Row := #[
  { source := "Elements/BookII/Prop01.lean", link := "../../heath/II/01.md", target := "heath/II/01.md" },   -- line 17
  { source := "Elements/BookII/Prop02.lean", link := "../../heath/II/02.md", target := "heath/II/02.md" },   -- line 15
  { source := "Elements/BookII/Prop03.lean", link := "../../heath/II/03.md", target := "heath/II/03.md" },   -- line 17
  { source := "Elements/BookII/Prop04.lean", link := "../../heath/II/04.md", target := "heath/II/04.md" },   -- line 20
  { source := "Elements/BookII/Prop05.lean", link := "../../heath/II/05.md", target := "heath/II/05.md" },   -- line 14
  { source := "Elements/BookII/Prop06.lean", link := "../../heath/II/06.md", target := "heath/II/06.md" },   -- line 13
  { source := "Elements/BookII/Prop07.lean", link := "../../heath/II/07.md", target := "heath/II/07.md" },   -- line 18
  { source := "Elements/BookII/Prop08.lean", link := "../../heath/II/08.md", target := "heath/II/08.md" },   -- line 19
  { source := "Elements/BookII/Prop09.lean", link := "../../heath/II/09.md", target := "heath/II/09.md" },   -- line 23
  { source := "Elements/BookII/Prop10.lean", link := "../../heath/II/10.md", target := "heath/II/10.md" },   -- line 23
  { source := "Elements/BookII/Prop11.lean", link := "../../heath/II/11.md", target := "heath/II/11.md" },   -- line 22
  { source := "Elements/BookII/Prop12.lean", link := "../../heath/II/12.md", target := "heath/II/12.md" },   -- line 10
  { source := "Elements/BookII/Prop13.lean", link := "../../heath/II/13.md", target := "heath/II/13.md" },   -- line 10
  { source := "Elements/BookII/Prop14.lean", link := "../../heath/II/14.md", target := "heath/II/14.md" },   -- line 20
  { source := "Elements/BookIII/Prop01.lean", link := "../../heath/III/01.md", target := "heath/III/01.md" },   -- line 16
  { source := "Elements/BookIII/Prop02.lean", link := "../../heath/III/02.md", target := "heath/III/02.md" },   -- line 12
  { source := "Elements/BookIII/Prop03.lean", link := "../../heath/III/03.md", target := "heath/III/03.md" },   -- line 12
  { source := "Elements/BookIII/Prop04.lean", link := "../../heath/III/04.md", target := "heath/III/04.md" },   -- line 9
  { source := "Elements/BookIII/Prop05.lean", link := "../../heath/III/05.md", target := "heath/III/05.md" },   -- line 7
  { source := "Elements/BookIII/Prop06.lean", link := "../../heath/III/06.md", target := "heath/III/06.md" },   -- line 8
  { source := "Elements/BookIII/Prop07.lean", link := "../../heath/III/07.md", target := "heath/III/07.md" },   -- line 12
  { source := "Elements/BookIII/Prop08.lean", link := "../../heath/III/08.md", target := "heath/III/08.md" },   -- line 14
  { source := "Elements/BookIII/Prop09.lean", link := "../../heath/III/09.md", target := "heath/III/09.md" },   -- line 16
  { source := "Elements/BookIII/Prop10.lean", link := "../../heath/III/10.md", target := "heath/III/10.md" },   -- line 14
  { source := "Elements/BookIII/Prop11.lean", link := "../../heath/III/11.md", target := "heath/III/11.md" },   -- line 11
  { source := "Elements/BookIII/Prop12.lean", link := "../../heath/III/12.md", target := "heath/III/12.md" },   -- line 10
  { source := "Elements/BookIII/Prop13.lean", link := "../../heath/III/13.md", target := "heath/III/13.md" },   -- line 13
  { source := "Elements/BookIII/Prop14.lean", link := "../../heath/III/14.md", target := "heath/III/14.md" },   -- line 11
  { source := "Elements/BookIII/Prop15.lean", link := "../../heath/III/15.md", target := "heath/III/15.md" },   -- line 17
  { source := "Elements/BookIII/Prop16.lean", link := "../../heath/III/16.md", target := "heath/III/16.md" },   -- line 18
  { source := "Elements/BookIII/Prop17.lean", link := "../../heath/III/17.md", target := "heath/III/17.md" },   -- line 12
  { source := "Elements/BookIII/Prop18.lean", link := "../../heath/III/18.md", target := "heath/III/18.md" },   -- line 13
  { source := "Elements/BookIII/Prop19.lean", link := "../../heath/III/19.md", target := "heath/III/19.md" },   -- line 9
  { source := "Elements/BookIII/Prop20.lean", link := "../../heath/III/20.md", target := "heath/III/20.md" },   -- line 11
  { source := "Elements/BookIII/Prop21.lean", link := "../../heath/III/21.md", target := "heath/III/21.md" },   -- line 9
  { source := "Elements/BookIII/Prop22.lean", link := "../../heath/III/22.md", target := "heath/III/22.md" },   -- line 10
  { source := "Elements/BookIII/Prop23.lean", link := "../../heath/III/23.md", target := "heath/III/23.md" },   -- line 13
  { source := "Elements/BookIII/Prop24.lean", link := "../../heath/III/24.md", target := "heath/III/24.md" },   -- line 21
  { source := "Elements/BookIII/Prop25.lean", link := "../../heath/III/25.md", target := "heath/III/25.md" },   -- line 21
  { source := "Elements/BookIII/Prop26.lean", link := "../../heath/III/26.md", target := "heath/III/26.md" },   -- line 18
  { source := "Elements/BookIII/Prop27.lean", link := "../../heath/III/27.md", target := "heath/III/27.md" },   -- line 14
  { source := "Elements/BookIII/Prop28.lean", link := "../../heath/III/28.md", target := "heath/III/28.md" },   -- line 14
  { source := "Elements/BookIII/Prop29.lean", link := "../../heath/III/29.md", target := "heath/III/29.md" },   -- line 12
  { source := "Elements/BookIII/Prop30.lean", link := "../../heath/III/30.md", target := "heath/III/30.md" },   -- line 17
  { source := "Elements/BookIII/Prop31.lean", link := "../../heath/III/31.md", target := "heath/III/31.md" },   -- line 16
  { source := "Elements/BookIII/Prop32.lean", link := "../../heath/III/32.md", target := "heath/III/32.md" },   -- line 16
  { source := "Elements/BookIII/Prop33.lean", link := "../../heath/III/33.md", target := "heath/III/33.md" },   -- line 17
  { source := "Elements/BookIII/Prop34.lean", link := "../../heath/III/34.md", target := "heath/III/34.md" },   -- line 13
  { source := "Elements/BookIII/Prop35.lean", link := "../../heath/III/35.md", target := "heath/III/35.md" },   -- line 14
  { source := "Elements/BookIII/Prop36.lean", link := "../../heath/III/36.md", target := "heath/III/36.md" },   -- line 16
  { source := "Elements/BookIII/Prop37.lean", link := "../../heath/III/37.md", target := "heath/III/37.md" }   -- line 15
]

/-- A row is a Book II (Prop01-Prop14) or Book III (Prop01-Prop37) proof file linking its own proposition's Heath page,
    the link as `../../heath/B/NN.md` and the target that link names: anything else is not what the ruling accepts. -/
def rowValid (r : Row) : Bool :=
  let book? := if r.source.startsWith "Elements/BookII/Prop" then some ("II", 14)
    else if r.source.startsWith "Elements/BookIII/Prop" then some ("III", 37) else none
  match book? with
  | none => false
  | some (b, maxProp) =>
    let pre := s!"Elements/Book{b}/Prop"
    let num := String.ofList ((r.source.toList.drop pre.length).take 2)
    let inRange := match num.toNat? with
      | some n => 1 <= n && n <= maxProp
      | none => false
    num.length == 2 && num.toList.all Char.isDigit && inRange && r.source == s!"{pre}{num}.lean" &&
      r.link == s!"../../heath/{b}/{num}.md" && r.target == s!"heath/{b}/{num}.md"

/-- Check any candidate accepted-link table and its metadata: non-empty single-line ruling and reason, every row valid
    within Book II (01-14) or Book III (01-37), no (source, link) twice, and 14 + 37 rows (uniquely pinning all 51). -/
def lintRows (rs : Array Row) (rul rsn : String) : Option String := Id.run do
  let badMeta (s : String) : Bool :=
    s.toList.all Char.isWhitespace || s.contains '\n' || s.contains '\r'
  if badMeta rul then return some "ruling is blank or multiline"
  if badMeta rsn then return some "reason is blank or multiline"
  for r in rs do
    if !rowValid r then return some s!"row {r.source} {r.link} is not a Book II/III proof linking its own Heath page"
  for i in [:rs.size] do
    for j in [i+1:rs.size] do
      if rs[i]!.source == rs[j]!.source && rs[i]!.link == rs[j]!.link then return some s!"row {rs[i]!.source} named twice"
  let two := (rs.filter (·.source.startsWith "Elements/BookII/")).size
  let three := (rs.filter (·.source.startsWith "Elements/BookIII/")).size
  if two != 14 || three != 37 then return some s!"{two} Book II and {three} Book III rows, not the ruled 14 and 37"
  return none

/-- The list's own check: every row valid, no (source, link) twice, 14 Book II rows and 37 Book III rows. -/
def lint : Option String := lintRows rows ruling reason

end V1.PublishAccepted
