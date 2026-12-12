import V1.Common
import Fidelity.Scan

namespace V1

structure BookIUnit where
  num : Nat
  short : String
  json : Base.Value
  deriving Inhabited

def bookZeroRoots : Array String := #["Elements/Foundations/", "Elements/Figure/"]

def isBookZero (rel : String) : Bool :=
  rel.endsWith ".lean" && bookZeroRoots.any (fun root => rel.startsWith root)

/-- Ownership comes from the unit charter, never from a module-name convention. -/
def ownedLean (u : BookIUnit) : Array String :=
  ((valField? u.json "charter" >>= fun c => valField? c "owns" >>= valList?).getD #[]
    |>.filterMap valStr?).filter (fun p => p.endsWith ".lean" && !p.startsWith "!")

def notOwnedBy (u : BookIUnit) (rel : String) : Bool :=
  rel.startsWith "Elements/" && rel.endsWith ".lean" && !(ownedLean u).contains rel

/-- Enumerate source even beneath cache-like names. File-only fixtures may have no
    Elements directory; the audit separately requires a nonempty shared source set. -/
def elementsLeanFiles (tree : System.FilePath) : IO (Array String) := do
  if !(← isPathDir (tree / "Elements")) then return #[]
  return (← walkRegularFiles (tree / "Elements") [] []).filter (·.endsWith ".lean")
    |>.map ("Elements/" ++ ·)

/-- All three forms use Fidelity's single lexical scan. On uncertainty the original bytes
    are retained: uncertainty may invalidate a read but cannot erase an input. -/
def blank (keepOpeners keepDocs dropEmpty : Bool) (src : String) : Except String String := .ok <| Id.run do
  let .ok sc := Fidelity.scan src | return src
  if !sc.unsure.isEmpty then return src
  let original := Fidelity.chars src
  let mut a := original
  for (i, j) in sc.comments do
    if Fidelity.starts original i "/-" &&
        (j < i + 4 || !Fidelity.starts original (j - 2) "-/") then return src
    let doc := Fidelity.starts original i "/--"
    if keepDocs && doc then continue
    let opener := if doc || Fidelity.starts original i "/-!" then 3 else 2
    for k in [i + (if keepOpeners then opener else 0):j] do
      if a[k]! != '\n' && a[k]! != '\r' then a := a.set! k ' '
  let lines := (String.ofList a.toList).splitOn "\n"
  if keepDocs then return String.ofList a.toList
  let lines := lines.map fun l =>
    String.ofList (l.toList.reverse.dropWhile (fun c => c == ' ' || c == '\t' || c == '\r')).reverse
  return String.intercalate "\n" (if dropEmpty then lines.filter (!·.isEmpty) else lines)

def textForm (src : String) : Except String String := blank false false true src
def codeForm (src : String) : Except String String := blank true false false src
def docForm (src : String) : Except String String := blank false true false src

end V1
