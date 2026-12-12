import V1.Chain.Types
import V1.Chain.Context
import V1.Controls.Registry

/-!
# Engine edge-check dispatch (E1; GF-01)

Every check body lives in its control's file under `V1/Controls/<ID>.lean` and is registered through
`V1.Controls.allChecks`. This module exposes only the registry list (`checkRegistryList`), lookup map
(`checkRegistry`), and edge evaluator (`evaluateAllEdges`).
-/

namespace V1.Chain

/-- Every check name the engine can call, in one list (hole 3: a name bound twice is a test failure and a lint
    error, never a silent last-wins). -/
def checkRegistryList : Array (String × EdgeCheckFn) := V1.Controls.allChecks

def checkRegistry : Std.HashMap String EdgeCheckFn :=
  Std.HashMap.ofList checkRegistryList.toList

/-- The engine's edge evaluation, with the call log of this run (B-107 part 3): `(check name, edge key)` recorded at
    each actual invocation of a registered check. A missing edge, a deferred placeholder's pass, a refused pass-through
    and an unknown check call nothing and are not logged (gofaster5 N1 review, F1 06). -/
def evaluateAllEdgesLogged (ctx : ChainCtx) (edges : Array ConcreteEdge)
    (allowDeferredPlaceholders : Bool := false) :
    IO (Std.HashMap String EdgeResult × Array (String × String)) := do
  let mut results : Std.HashMap String EdgeResult := {}
  let mut calls : Array (String × String) := #[]
  for e in edges do
    let res ← match e.status with
      | .missing => pure EdgeResult.missing
      | .built =>
        if e.check == "release_gate" && e.id != "release_gate" then
          if allowDeferredPlaceholders && isDeferredEdgeId e.id then
            pure EdgeResult.pass
          else
            pure (EdgeResult.fail #[{
              key := s!"passthrough_check:{e.id}"
              msg := s!"edge '{e.id}' may not use pass-through check 'release_gate'"
            }])
        else
          match checkRegistry[e.check]? with
          | some fn =>
            calls := calls.push (e.check, e.key)
            fn ctx e
          | none => pure (EdgeResult.fail #[{ key := "unknown_check", msg := s!"unknown edge check '{e.check}'" }])
    results := results.insert e.key res
  return (results, calls)

def evaluateAllEdges (ctx : ChainCtx) (edges : Array ConcreteEdge)
    (allowDeferredPlaceholders : Bool := false) :
    IO (Std.HashMap String EdgeResult) := do
  let (results, _) ← evaluateAllEdgesLogged ctx edges allowDeferredPlaceholders
  return results

end V1.Chain
