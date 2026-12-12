import V1.Common
import V1.Controls.Core
import V1.Controls.Adapt

/-!
# E08: no step held in a definition: Book I main proofs reach no Book II definition

Tier `lean` (unit). Moved from FIX6C `V1/Chain/Checks.lean` (`checkProofNoDefII`), with one fail-closed delta
(review b05, E08-F1): its declared input `Elements/Foundations/DefinitionsII.lean` must be present and nonempty, or
the walk has no target and every proof would pass.
-/

namespace V1.Controls.E08

open V1.Chain
open V1.Controls

/-! ## Core -/

structure Facts where
  timedOutMods : Std.HashSet String
  failedBuildMods : Std.HashMap String String
  builtModules : Array String
  envAuditTimedOut : Bool
  envAuditErr? : Option String
  envAudit? : Option EnvAudit
  defIIReached : Std.HashMap String (Array String)

def core (inp : CoreIn) (f : Facts) (u : BookIUnit) : IO CoreOut := do
  let expectedMod := unitExpectedMod u
  if f.timedOutMods.contains expectedMod then
    return CoreOut.ofTimeout "build" s!"timeout: {expectedMod} build exceeded time limit"
  if let some modErr := f.failedBuildMods[expectedMod]? then
    return CoreOut.ofFindings #[{ key := s!"build:{expectedMod}", msg := s!"{expectedMod} build failed: {clipStr (trimStr modErr) 80}" }]
  if !f.builtModules.contains expectedMod then
    return CoreOut.ofFindings #[{ key := s!"build:{expectedMod}", msg := s!"{expectedMod} did not build" }]
  if f.envAuditTimedOut then
    return CoreOut.ofTimeout "env_audit" "timeout: chain env probe exceeded time limit"
  if let some ae := f.envAuditErr? then
    return CoreOut.ofFindings #[{ key := "env_audit", msg := ae }]
  if f.envAudit?.isNone then
    return CoreOut.ofFindings #[{ key := "env_audit", msg := "missing env audit" }]
  -- The walk's targets are the constants of this declared input. Removed or emptied, it would leave every proof
  -- reaching none of them, a pass; its removal is its own finding instead (review b05, E08-F1).
  let defII := "Elements/Foundations/DefinitionsII.lean"
  match ← inp.readDeclared defII with
  | .error e => return CoreOut.ofFindings #[e]
  | .ok txt =>
    if (trimStr txt).isEmpty then
      return CoreOut.ofFindings #[inputEmpty defII s!"{defII} is empty"]
  match f.defIIReached[u.short]? with
  | none =>
    return CoreOut.ofFindings #[{
      key := s!"def_ii_unchecked:{u.short}"
      msg := s!"Elements.BookI.Prop{u.num} DefinitionsII reachability was not checked by probe"
    }]
  | some hits =>
    if hits.isEmpty then return {}
    return CoreOut.ofFindings #[{
      key := s!"def_ii:{u.short}"
      msg := s!"Elements.BookI.Prop{u.num} reaches DefinitionsII: {String.intercalate ", " hits.toList}"
    }]

private def e08Causes : Array String := #["build", "env_audit", "def_ii_unchecked", "def_ii"]

def control : Control := {
  id := "E08"
  family := "edition"
  scope := "unit"
  control := "No step held in a definition: Book I main proofs reach no Book II definition"
  redWhen := "reaching one"
  upstream := "E04"
  release := "v1"
  note := "Round 7 addendum: constant walk from Prop<n> and its where parts to DefinitionsII"
  edges := #[{
    id := "proof_no_def_ii"
    fromPats := #["statement:u"]
    toPat := "proof:u"
    check := "proof_no_def_ii"
    status := .built
    order := 70
    note := "E08: Main Prop<n> and its where parts reach no constant declared in Elements/Foundations/DefinitionsII.lean"
  }]
  routes := #[{
    check := "proof_no_def_ii"
    clean := "testdata/chain/clean"
    plant := "testdata/chain/bad-proof-no-def-ii"
    target := "proof:I.1"
    key := "def_ii:I.1"
    keyPrefix := "def_ii:"
  }]
  inputs := #["Elements/BookI/PropNN.lean", "Elements/Foundations/DefinitionsII.lean"]
  causes := e08Causes
  legacyCauses := e08Causes
}

end V1.Controls.E08

/-! ## Adapter -/

namespace V1.Controls.E08

open V1.Chain
open V1.Controls

def facts (ctx : ChainCtx) (_u : BookIUnit) : Facts := {
  timedOutMods := ctx.timedOutMods
  failedBuildMods := ctx.failedBuildMods
  builtModules := ctx.builtModules
  envAuditTimedOut := ctx.envAuditTimedOut
  envAuditErr? := ctx.envAuditErr?
  envAudit? := ctx.envAudit?
  defIIReached := ctx.defIIReached
}

def checks : Array (String × EdgeCheckFn) := #[
  ("proof_no_def_ii", leanUnitAdapter core facts)
]

end V1.Controls.E08

namespace V1.Chain

def checkProofNoDefII : EdgeCheckFn :=
  V1.Controls.leanUnitAdapter V1.Controls.E08.core V1.Controls.E08.facts

end V1.Chain
