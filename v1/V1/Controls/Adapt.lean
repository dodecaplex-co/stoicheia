import V1.Chain.Types
import V1.Chain.Context
import V1.Controls.Core

/-!
# Adapters: from the engine's `ChainCtx` to a core, and back (E1; GF-01)

The only place a control meets the engine. When the engine changes `ChainCtx` or `EdgeResult` (FIX6, round 10), this
file and the tier-lean `facts` functions move; cores do not.
-/

namespace V1.Chain

/-- An edge check, as the engine calls it (moved here from `Checks.lean`). -/
abbrev EdgeCheckFn := ChainCtx → ConcreteEdge → IO EdgeResult

end V1.Chain

namespace V1.Controls

open V1.Chain

/-- A core's result as the engine's edge result, in FIX6C's shape: findings first, and a timeout beside them is kept
    in the failure as a `timeout:<step>` entry (a timeout never erases a finding, and a finding never hides an
    unfinished step); else the first timeout (never a pass); else a pass. With `CoreOut.ofLegacy` it equals FIX6C's
    `toEdgeResult` on the same findings. -/
def toEdgeResult (o : CoreOut) : EdgeResult :=
  if !o.findings.isEmpty then
    .fail (o.findings ++ o.timeouts.map fun t => { key := s!"timeout:{t.step}", msg := t.msg })
  else match o.timeouts[0]? with
    | some t => .timeout t.step t.msg
    | none => .pass

/-- The inputs a core sees in a chain run: `ChainCtx.inputs`, built once by `buildChainCtx` with the same producers
    and the same resolver as `CoreIn.load`. While `ChainCtx` still holds its own copies of the file-level fields
    (`tree`, `units`, `nodeFiles`, `fileToNodes`, `heathStore`, `unitErrs`, the overlap catalogue), those copies win:
    an old test that builds `{ ctx with tree := t }` reaches the core unchanged (E1: no behaviour change). The engine
    round that drops the copies makes this `ctx.inputs`. -/
def CoreIn.ofCtx (ctx : ChainCtx) : CoreIn :=
  { ctx.inputs with
    tree := ctx.tree, units := ctx.units, nodeFiles := ctx.nodeFiles, fileToNodes := ctx.fileToNodes,
    heath := ctx.heathStore, unitErrs := ctx.unitErrs, overlapHeadingOk := ctx.overlapHeadingOk,
    overlapRows := ctx.overlapRows, overlapParseErrs := ctx.overlapParseErrs }

/-- The adapter of a tier-file unit core. -/
def unitAdapter (core : CoreIn → BookIUnit → IO CoreOut) : EdgeCheckFn := fun ctx e => do
  let some u := e.unit? | return .fail #[{ key := "unit", msg := "missing unit on edge" }]
  return toEdgeResult (← core (CoreIn.ofCtx ctx) u)

/-- The adapter of a tier-file global core. -/
def globalAdapter (core : CoreIn → IO CoreOut) : EdgeCheckFn := fun ctx _ => do
  return toEdgeResult (← core (CoreIn.ofCtx ctx))

/-- E1 (hole 3): the one edge function of a tier-file check, made from its registered core. `V1/Controls/All.lean`
    registers exactly this for every entry of a control's `cores`; no file binds a tier-file check by hand. -/
def fileCoreAdapter : FileCore → EdgeCheckFn
  | .unit run => unitAdapter run
  | .global run => globalAdapter run

/-- The adapter of a tier-lean unit core. `facts` copies, from the engine's Lean step, exactly the data the core
    declares in its own `Facts` structure (plain data: never `ChainCtx` itself). A bounded step the engine runs lazily
    and memoizes per run (today the kernel check) is copied as the engine's own action, never run here:
    `kernel := ensureKernelChecked ctx`; the core runs `← f.kernel` where the old body ran it (hole 5). -/
def leanUnitAdapter {F : Type} (core : CoreIn → F → BookIUnit → IO CoreOut) (facts : ChainCtx → BookIUnit → F) :
    EdgeCheckFn := fun ctx e => do
  let some u := e.unit? | return .fail #[{ key := "unit", msg := "missing unit on edge" }]
  return toEdgeResult (← core (CoreIn.ofCtx ctx) (facts ctx u) u)

/-- The adapter of a tier-lean global core. -/
def leanGlobalAdapter {F : Type} (core : CoreIn → F → IO CoreOut) (facts : ChainCtx → F) : EdgeCheckFn :=
  fun ctx _ => do
    return toEdgeResult (← core (CoreIn.ofCtx ctx) (facts ctx))

/-- A `ChainCtx` with only the file-level inputs filled (no Lean step): what the tier-file harness hands to the
    registered edge function, so a PRESENT proof runs the very function the chain runs (hole 3). -/
def ctxOfInputs (inp : CoreIn) : ChainCtx :=
  { (default : ChainCtx) with
    tree := inp.tree, units := inp.units, nodeFiles := inp.nodeFiles, fileToNodes := inp.fileToNodes,
    heathStore := inp.heath, heathDir? := inp.heath.dir?, unitErrs := inp.unitErrs,
    overlapHeadingOk := inp.overlapHeadingOk, overlapRows := inp.overlapRows,
    overlapParseErrs := inp.overlapParseErrs, inputs := inp }

end V1.Controls
