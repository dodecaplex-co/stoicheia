import V1.Views.Inputs
namespace V1.Views
abbrev Edge := String × String

def edgeLess (a b : Edge) : Bool := refLess a.2 b.2 || (refKey a.2 == refKey b.2 && refLess a.1 b.1)
def heathEdges (book : String) (count : Nat) (i : Inputs) : M (Array Edge) := do
 let mut edges := #[]
 for n in [1:count+1] do
  let h := i.heathAt book n
  if h.enunciation.isEmpty then badAt s!"heath/{book}/{pad n}.md" "missing" "required graph input"
  for p in #[h.enunciation] ++ h.proof do
   for m in rx "\\[([^\\[\\]]*?)\\]" p do
    let inner := group p m "1"
    for part in inner.splitOn ";" do
     let part := trim part
     for m in rx "^([IVX]+)\\.\\s*(\\d+)(?:,\\s*Por\\.)?$" part do
      let c := group part m "1" ++ "." ++ toString ((group part m "2").toNat?.getD 0)
      if c != s!"{book}.{n}" then edges := edges.push (c,s!"{book}.{n}")
 return (unique edges).qsort edgeLess

def leanEdges (facts : Lean.Json) (book : String) : Array Edge := Id.run do
 let mut edges := #[]
 for (_,p) in jp facts do
  let r := parseRef (str p "ref")
  if r.book != book then continue
  for c in strs p "cites" do
   let parent := (parseRef c).parent
   if parent != r.parent then edges := edges.push (parent,r.parent)
 return (unique edges).qsort edgeLess

def graphNode (s : String) : String := s.replace "." ""
def arrows (n : Nat) : String := s!"{n} arrow{plural n}"
def mermaid (book : String) (count : Nat) (facts : Lean.Json) (edges : Array Edge) (dashed : Array Edge := #[]) : Array String := Id.run do
 let earlier := sortRefs (unique ((edges.filter (fun e => (parseRef e.1).book != book)).map (·.1)))
 let mut out := #["```mermaid","graph TD"]
 out := out ++ earlier.map (fun c => s!"  {graphNode c}[\"{c}\"]")
 for n in [1:count+1] do out := out.push s!"  {book}{n}[\"{book}.{n}\"]"
 for (c,d) in edges.qsort edgeLess do out := out.push s!"  {graphNode c} {if dashed.contains (c,d) then "-.->" else "-->"} {graphNode d}"
 out := out ++ #["  classDef proved fill:#d4edda,stroke:#2e7d32,color:#1b5e20","  classDef sketched fill:#eeeeee,stroke:#9e9e9e,color:#424242"]
 if !earlier.isEmpty then out := out ++ #["  classDef earlier fill:#ffffff,stroke:#9e9e9e,color:#424242","  class " ++ txt (earlier.map graphNode) "," ++ " earlier"]
 let refs := (Array.range count).map (fun n => s!"{book}.{n+1}")
 let proved := refs.filter (fun r => #["proved","proved-pending"].contains (str (jf facts r) "status"))
 let sketched := refs.filter (!proved.contains ·)
 if !proved.isEmpty then out := out.push ("  class " ++ txt (proved.map graphNode) "," ++ " proved")
 if !sketched.isEmpty then out := out.push ("  class " ++ txt (sketched.map graphNode) "," ++ " sketched")
 return out.push "```"

def earlierTable (book : String) (count : Nat) (earlier heath : Array Edge) : Array String := Id.run do
 let mut out := #["<details><summary>The propositions of earlier books that each proof cites</summary>","","| Proposition | Lean cites | Of these, among Heath's references |","|---|---|---|"]
 for n in [1:count+1] do
  let ref := s!"{book}.{n}"
  let cited := sortRefs (unique ((earlier.filter (·.2 == ref)).map (·.1)))
  if cited.isEmpty then continue
  let heaths := cited.filter (fun c => heath.contains (c,ref))
  out := out.push s!"| {entryLink ref} | {txt cited ", "} | {orElse (txt heaths ", ") "none"} |"
 return out ++ #["","</details>"]

def graphBook (book : String) (i : Inputs) : M (Array String) := do
 let count := (books.find? (·.1 == book)).map (·.2) |>.getD 0
 let heath ← heathEdges book count i
 let lean := leanEdges i.facts book
 let both := lean.filter heath.contains
 let leanOnly := lean.filter (!heath.contains ·)
 let heathOnly := heath.filter (!lean.contains ·)
 if both.size + leanOnly.size != lean.size || both.size + heathOnly.size != heath.size then badAt ("graph." ++ book) "count-mismatch" "edge sets do not partition"
 let mut out := #["## Book " ++ book,"","### From Heath's references","",arrows heath.size ++ ".",""]
 out := out ++ mermaid book count i.facts heath ++ #["","### From the Lean",""]
 if !(Array.range count).any (fun n => has i.facts s!"{book}.{n+1}") then out := out ++ #["_The certificate has no entries for this book yet._",""]
 else
  let own := lean.filter (fun e => (parseRef e.1).book == book)
  let earlier := lean.filter (!own.contains ·)
  if book == "I" || earlier.isEmpty then
   out := out ++ #[s!"{arrows lean.size}: {both.size} also among Heath's references (solid) and {leanOnly.size} only in the Lean (dashed).",""]
   out := out ++ mermaid book count i.facts lean leanOnly ++ #[""]
  else
   let ownBoth := own.filter heath.contains
   out := out ++ #[s!"{arrows lean.size}: {both.size} also among Heath's references and {leanOnly.size} only in the Lean. The graph draws the {arrows own.size} between propositions of Book {book}, {ownBoth.size} solid and {own.size-ownBoth.size} dashed; the table under it lists the other {earlier.size}, to propositions of earlier books.",""]
   out := out ++ mermaid book count i.facts own leanOnly ++ #[""] ++ earlierTable book count earlier heath ++ #[""]
  if !heathOnly.isEmpty then
   let missing := txt (heathOnly.map fun (c,d) => entryLink c ++ " in " ++ entryLink d) "; "
   out := out ++ #[s!"Heath's references that the Lean does not cite, {heathOnly.size} of his {heath.size}: {missing}.",""]
  else out := out ++ #[s!"The Lean cites all {heath.size} of Heath's references.",""]
 out := out ++ #[s!"<details><summary>The {count} propositions of Book {book}</summary>",""]
 for n in [1:count+1] do out := out.push s!"- {entryLink s!"{book}.{n}"}: {(titles book)[n-1]!}"
 return out ++ #["","</details>",""]

def graph (i : Inputs) : M String := do
 let scope := i.publishedBooks.getD (books.map (·.1))
 let contents := (Array.range scope.size).map fun j =>
  let book := scope[j]!; let suffix := if j == 0 then "" else s!"-{j}"
  s!"Book {book}: [from Heath's references](#from-heaths-references{suffix}), [from the Lean](#from-the-lean{suffix})"
 -- f1t-certkey: Heath's p. 83 sentence is `heathP83Quotation`, as the certificate quotes it ("Such", as Heath prints it)
 let mut out := #[graphAttributionLine ++ "\n","# Who uses whom","","Two graphs for each book, in which each arrow runs from a proposition to one that uses it, and a porism or a companion is drawn as its proposition. Green: proved in Lean; grey: stated in Lean, not yet proved; white: a proposition of an earlier book.","", "- **From Heath's references.** An arrow for each earlier proposition that Heath's translation names in square brackets, such as \"[I. 4]\", in a proposition's enunciation or proof. The brackets are Heath's editorial references, not Euclid's words: as Heath says, \"" ++ heathP83Quotation ++ "\" (vol. 1, p. 83, [scan leaf n103](https://archive.org/details/thirteenbookseu02heibgoog/page/n103)). A missing bracket does not mean that Euclid gave no reason, and a bracket is Heath's pointer, not a checked reconstruction of the argument.", "- **From the Lean.** An arrow for each proposition that a proof in Lean cites, as [the certificate](CERTIFICATE.md) records it. Solid arrows are also among Heath's references; dashed ones only the Lean draws. Most dashed arrows come from shared steps, lemmas proved once and used by many proofs, which bring in the propositions they rest on ([the certificate](CERTIFICATE.md#shared-steps) says more). For each book after Book I the graph draws only the book's own propositions, and a table under it lists the earlier propositions each proof cites. A line under the graph names any of Heath's references that the Lean does not cite.","",txt contents " · ",""]
 for book in scope do out := out ++ (← graphBook book i)
 return txt out
end V1.Views
