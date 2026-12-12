import Verify.Pattern
import Verify.Regex
import Verify.Json

namespace Verify

inductive UnitOutcome where
  | ok | noProof | noSignature | signatureBad | proofNotJson | proofOfOther | ownsNoFile
  | contentDiffers | usesDiffers | contractDiffers | generatedFromDiffers | citeGone | checkNotPassed
  deriving Repr, BEq, DecidableEq

def UnitOutcome.code : UnitOutcome → String
  | .ok => "ok"
  | .noProof => "no-proof"
  | .noSignature => "no-signature"
  | .signatureBad => "signature-bad"
  | .proofNotJson => "proof-not-json"
  | .proofOfOther => "proof-of-other"
  | .ownsNoFile => "owns-no-file"
  | .contentDiffers => "content-differs"
  | .usesDiffers => "uses-differs"
  | .contractDiffers => "contract-differs"
  | .generatedFromDiffers => "generated-from-differs"
  | .citeGone => "cite-gone"
  | .checkNotPassed => "check-not-passed"

inductive PathOutcome where
  | unownedPath | noProofByDesign
  deriving Repr, BEq, DecidableEq

structure Unit where
  id : String
  short : String
  kind : String
  owns : Array Pattern := #[]
  uses : Array String := #[]
  deriving Repr, BEq, Inhabited

structure ViewRule where
  regex : ViewRegex
  unit : String
  deriving Repr, Inhabited

structure Graph where
  units : Array Unit := #[]
  proofKinds : Array String := #[]
  records : Array String := #[]
  views : Array ViewRule := #[]
  deriving Repr, Inhabited

def Graph.parse (j : JValue) : Result Graph := do
  let units ← (← (← j.get "units").array).mapM fun u => do
    let charter ← u.get "charter"
    let owns ← (← charter.get "owns").strings
    let uses ← (← (← charter.get "uses").array).mapM fun x => x.stringAt "unit"
    let id ← u.stringAt "id"
    let short ← u.stringAt "short"
    let kind ← u.stringAt "kind"
    return (⟨id, short, kind, owns.map Pattern.parse, uses⟩ : Unit)
  let proofKinds ← (j.getD "proof_kinds" (.arr #[])).strings
  let records ← (j.getD "records" (.arr #[])).strings
  let views ← (← (j.getD "views" (.arr #[])).array).mapM fun v => do
    return {regex := ← ViewRegex.parse (← v.stringAt "regex"), unit := ← v.stringAt "unit" : ViewRule}
  return ⟨units, proofKinds, records, views⟩

/-- Indices identify graph entries even when ids or short names are duplicated. -/
def Graph.byId (g : Graph) (name : String) : Option Nat := Id.run do
  let mut found := none
  for i in [:g.units.size] do
    if g.units[i]!.id == name then found := some i
  return found

def Graph.resolve (g : Graph) (name : String) : Option Nat := Id.run do
  if let some i := g.byId name then return some i
  let mut found := none
  for i in [:g.units.size] do
    if g.units[i]!.short == name then found := some i
  return found

def Unit.claims (u : Unit) (path : String) : Bool :=
  match u.owns.find? (fun p => p.matches path) with
  | some p => !p.exclusion
  | none => false

def Graph.owner (g : Graph) (path : String) : Result (Option Nat) := do
  let chars := path.toList.toArray
  let mut found := none
  for i in [:g.units.size] do
    let claim := (g.units[i]!.owns.find? (·.matchesChars chars)).any (! ·.exclusion)
    if claim then
      if found.isSome then throw s!"multiple units own {path}"
      found := some i
  return found

def Graph.proofBearing (g : Graph) (u : Unit) : Bool := g.proofKinds.contains u.kind

/-- Breadth-first, first-encounter closure. The start is never included. -/
def Graph.closure (g : Graph) (start : Unit) : Result (Array Nat) := do
  let mut queue := start.uses
  let mut cursor := 0
  let mut result : Array Nat := #[]
  let mut seen : Array String := #[start.id]
  -- At most one expansion per graph id; the queue is consequently finite.
  for _ in [:1 + g.units.foldl (fun n u => n + u.uses.size) start.uses.size] do
    if cursor >= queue.size then break
    let name := queue[cursor]!
    cursor := cursor + 1
    let some i := g.resolve name | throw s!"unknown used unit {name}"
    let u := g.units[i]!
    if !seen.contains u.id then
      seen := seen.push u.id
      result := result.push i
      queue := queue ++ u.uses
  return result

def Graph.recordOwner (g : Graph) (path : String) : Option Nat := Id.run do
  let mut result := none
  for i in [:g.units.size] do
    for pattern in g.records do
      if pattern.replace "{short}" g.units[i]!.short == path then result := some i
  return result

def Graph.viewUnit (g : Graph) (path : String) : Result (Option String) := do
  for rule in g.views do
    if let some groups := rule.regex.matchStart path then
      let b := (groups[0]?.bind id).getD ""
      let mut n := ""
      if groups.size > 0 then
        let some last := groups[groups.size - 1]! | throw "last regex group did not participate"
        if !last.isEmpty && last.toList.all (fun c => c >= '0' && c <= '9') then
          n := toString (last.toNat?.getD 0)
      return some ((rule.unit.replace "{n}" n).replace "{b}" b)
  return none

structure Check where
  id : String
  kinds : Array String
  deriving Repr, Inhabited

structure Register where
  checks : Array Check
  byKind : JValue
  when : JValue
  deriving Repr, Inhabited

def Register.parse (j : JValue) : Result Register := do
  let checks ← (← (← j.get "checks").array).mapM fun c => do
    return { id := ← c.stringAt "id", kinds := ← (← c.get "kinds").strings : Check }
  return ⟨checks, j.getD "by_kind" (.obj #[]), j.getD "when" (.obj #[])⟩

abbrev Findings := Array (String × String)
def parseFindings (j : JValue) : Result Findings := do
  (← (← j.get "findings").array).mapM fun f => do
    return (← f.stringAt "unit", ← f.stringAt "check")

/-- Failed reads are values, so unrelated/unreached files cannot preempt a refusal. -/
structure Tree where
  files : Array String
  digest : String → Result (Option String)
  /-- Index for this immutable tree and graph. Errors stay deferred until V9.
  Absent for small/ad hoc pure test trees, which use the direct implementation. -/
  filesByUnit : Option (Result (Std.HashMap String (Array String))) := none

abbrev DigestMap := Array (String × String)

structure ProofCheck where
  id : String
  result : Result String
  basis : Result String

structure Cite where
  entry : Result String
  kind : Result String
  via : Result String

/-- Each field is decoded independently: only the reached rule forces its errors. -/
structure Proof where
  schema : Option JValue
  unit : Option JValue
  contentDigest : Result String
  contentFiles : Result (Array (String × JValue))
  uses : Result (Array (String × JValue))
  contractDigest : Result String
  checks : Result (Array ProofCheck)
  cites : Result (Array Cite)
  generatedFrom : Result (Array (String × JValue))

def Proof.parse (j : JValue) : Result Proof := do
  let _ ← j.object
  return {
    schema := j.get? "schema"
    unit := j.get? "unit"
    contentDigest := do (← j.get "content").stringAt "digest"
    contentFiles := do (← (← j.get "content").get "files").object
    uses := do (← j.get "uses").object
    contractDigest := do (← j.get "contract").stringAt "digest"
    checks := do
      (← (← j.get "checks").array).mapM fun c => do
        return {id := ← c.stringAt "id", result := c.stringAt "result", basis := c.stringAt "basis"}
    cites := do
      return (← (j.getD "cites" (.arr #[])).array).map fun c =>
        {entry := c.stringAt "entry", kind := c.stringAt "kind", via := c.stringAt "via"}
    generatedFrom := (j.getD "generated_from" (.obj #[])).object
  }

end Verify
