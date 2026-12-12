import V1.Views.Page
import V1.Views.Certificate
import V1.Views.Graph
namespace V1.Views

structure Finding where
 key : String
 message : String
 deriving Repr, BEq, Inhabited
structure Result where
 findings : Array Finding := #[]
 dependencies : Array String := #[]
 deriving Inhabited

def passageAnchor (s : String) : String := if s.startsWith "# " && !(contains s "\n") then "title" else "passage-" ++ digest12 s

/-- LCS alignment produces one cause per contiguous edit, not a cascade from
    blank-line lookahead. Keys use expected passages and insertion context. -/
def differences (control unit path generated committed : String) : Array Finding := Id.run do
 if generated == committed then return #[]
 let xs := (generated.splitOn "\n").toArray
 let ys := (committed.splitOn "\n").toArray
 -- A repeated block belongs to its own nearest unique source line. An
 -- identical blank/fence elsewhere must not renumber this finding.
 let mut counts : Std.HashMap String Nat := {}
 for x in xs do counts := counts.insert x (counts[x]?.getD 0 + 1)
 let mut contexts := #["start"]
 for x in xs do
  contexts := contexts.push (if counts[x]? == some 1 then x else contexts.back!)
 let mut lo := 0
 while lo < xs.size && lo < ys.size && xs[lo]! == ys[lo]! do lo := lo+1
 let mut ex := xs.size; let mut ey := ys.size
 while ex > lo && ey > lo && xs[ex-1]! == ys[ey-1]! do ex := ex-1; ey := ey-1
 let a := xs.extract lo ex; let b := ys.extract lo ey
 let w := b.size+1
 let mut dp := Array.replicate ((a.size+1)*w) 0
 for ii in [:a.size] do
  let i := a.size-1-ii
  for jj in [:b.size] do
   let j := b.size-1-jj
   dp := dp.set! (i*w+j) (if a[i]! == b[j]! then 1+dp[(i+1)*w+j+1]! else max dp[(i+1)*w+j]! dp[i*w+j+1]!)
 let mut i := 0; let mut j := 0
 let mut out := #[]
 while i < a.size || j < b.size do
  if i < a.size && j < b.size && a[i]! == b[j]! then i := i+1; j := j+1; continue
  let beginI := i; let beginJ := j
  while i < a.size || j < b.size do
   if i < a.size && j < b.size && a[i]! == b[j]! then break
   if j < b.size && (i >= a.size || dp[i*w+j+1]! >= dp[(i+1)*w+j]!) then j := j+1 else i := i+1
  let expected := txt (a.extract beginI i)
  let actual := txt (b.extract beginJ j)
  let condition := if beginI == i then "extra" else if beginJ == j then "missing" else "changed"
  let previous := contexts[lo+beginI]!
  let anchor := if condition == "extra" then "extra-" ++ digest12 actual else passageAnchor expected
  let expectedBlock := a.extract beginI i
  let occurrence := if condition == "extra" then
    1 + (out.filter (fun f => f.key.startsWith s!"{control}:{unit}:{anchor}-after-{digest12 previous}-")).size
   else 1 + ((Array.range (lo+beginI)).filter (fun k => contexts[k]! == previous && xs.extract k (k+expectedBlock.size) == expectedBlock)).size
  let anchor := if anchor == "title" then anchor else anchor ++ s!"-after-{digest12 previous}-occurrence-{occurrence}"
  out := out.push {key := s!"{control}:{unit}:{anchor}:{condition}",message := s!"{path}: after {Fidelity.jsonQuote previous}; generated {i-beginI} line(s) {Fidelity.jsonQuote expected}; committed {j-beginJ} line(s) {Fidelity.jsonQuote actual}"}
 return out

def committedText (p : String) : M String := readInput p false

def checkText (control unit path generated : String) : M (Array Finding) := do
 return differences control unit path generated (← committedText path)

def checkE13 (n : Nat) (i : Inputs) : M (Array Finding) := do
 if n < 1 || n > 48 then badAt "unit" "out-of-range" "E13 unit must be I.1 through I.48"
 checkText "E13" s!"I.{n}" s!"book/I/{pad n}.md" (← page n i)
/-- R594: the aggregate document contains only the explicitly published books. -/
def checkX03 (i : Inputs) : M (Array Finding) := do checkText "X03" "release" "CERTIFICATE.md" (← certificate i)
def checkX04 (i : Inputs) : M (Array Finding) := do checkText "X04" "release" "GRAPH.md" (← graph i)

def runCheck (tree : System.FilePath) (control : String) (unit : Option Nat) : IO Result := do
 let action : M (Array Finding) := do
  if control == "E13" then
   let some n := unit | badAt "unit" "missing" "E13 requires an explicit unit"
   if n < 1 || n > 48 then badAt "unit" "out-of-range" "E13 unit must be I.1 through I.48"
   checkE13 n (← loadInputs (some n))
  else if control == "X03" then checkX03 (← loadInputs none false #[] true)
  else if control == "X04" then checkX04 (← loadInputs none true #[] true)
  else badAt "control" "unknown" "expected E13, X03 or X04"
 let (result,state) ← action.run.run {root := tree}
 let label := if control == "E13" then unit.map (fun n => s!"I.{n}") |>.getD "unit"
  else if control == "X03" || control == "X04" then "release" else "unit"
 match result with
 | .ok fs => return {findings := fs,dependencies := state.deps}
 | .error errors => return {findings := errors.map (fun e => {key := keyToken s!"{control}:{label}:{e.anchor}:{e.condition}",message := e.message}),dependencies := state.deps}
end V1.Views
