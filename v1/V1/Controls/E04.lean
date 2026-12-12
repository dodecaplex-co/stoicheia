import V1.Common
import V1.Prove
import V1.Controls.Core
import V1.Controls.Adapt

/-!
# E04: kernel: proved, no sorry anywhere, leanchecker

Tier `lean` (unit, with lazy `f.kernel`). Moved verbatim from FIX6C `V1/Chain/Checks.lean`
(`checkProveKernel`).
-/

namespace V1.Controls.E04

open V1.Chain
open V1.Controls

/-! ## Core -/

structure Facts where
  foundationBuildTimedOut : Bool
  foundationBuildOk : Bool
  foundationBuildLog : String
  timedOutMods : Std.HashSet String
  failedBuildMods : Std.HashMap String String
  builtModules : Array String
  envAuditTimedOut : Bool
  envAuditErr? : Option String
  envAudit? : Option EnvAudit
  buildOk : Bool
  sorryMods : Std.HashSet String
  sorryDeclMods : Array (String × String)
  entryWalked : Std.HashSet String
  entryBadAxioms : Std.HashMap String (Array String)
  releaseUnitFails : Std.HashMap String (Array ReleaseIFinding)
  declaredAxiomMods : Std.HashMap String String
  freshByRef : Std.HashMap String Base.Value
  factsOutcome : StepOutcome
  freshFacts? : Option Base.Value
  kernel : IO ChainKernelState

def core (inp : CoreIn) (f : Facts) (u : BookIUnit) : IO CoreOut := do
  let expectedMod := unitExpectedMod u
  let mut fs : Array Finding := #[]
  if f.foundationBuildTimedOut then
    return CoreOut.ofLegacy (foundationBuildTimeoutFindings inp.units f.failedBuildMods f.timedOutMods)
  if !f.foundationBuildOk then
    return CoreOut.ofFindings #[{ key := "build:foundations", msg := s!"foundation build failed: {clipStr (trimStr f.foundationBuildLog) 80}" }]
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

  let ks ← f.kernel
  if f.buildOk then
    let mut nonAuditSeen := false
    let mut failedRoots : Array String := #[]
    let mut timedOutRoots : Array String := #[]
    for (r, o) in ks.outcomes.toList do
      if !isAuditMod r then
        nonAuditSeen := true
        match o with
        | .pass => pure ()
        | .fail _ => failedRoots := failedRoots.push r
        | .timeout _ _ => timedOutRoots := timedOutRoots.push r
    if !nonAuditSeen then
      fs := fs.push { key := s!"leanchecker:{expectedMod}", msg := "leanchecker did not check non-Audit roots" }
    if !failedRoots.isEmpty then
      fs := fs.push { key := s!"leanchecker:{expectedMod}", msg := s!"leanchecker failed ({String.intercalate ", " (sortStrs failedRoots).toList})" }
    if !timedOutRoots.isEmpty then
      fs := fs.push { key := s!"timeout:leanchecker:{expectedMod}", msg := s!"timeout: leanchecker exceeded time limit ({String.intercalate ", " (sortStrs timedOutRoots).toList})" }
  else
    match ks.outcomes[expectedMod]? with
    | some .pass => pure ()
    | some (.fail _) =>
      fs := fs.push { key := s!"leanchecker:{expectedMod}", msg := s!"leanchecker failed ({expectedMod})" }
    | some (.timeout step _) =>
      fs := fs.push { key := s!"timeout:{step}:{expectedMod}", msg := s!"timeout: leanchecker exceeded time limit ({expectedMod})" }
    | none =>
      fs := fs.push { key := s!"leanchecker:{expectedMod}", msg := s!"leanchecker did not check {expectedMod}" }
  if f.sorryMods.contains expectedMod then
    fs := fs.push { key := s!"sorry:{expectedMod}", msg := s!"sorry detected in {expectedMod}" }
  for (declName, dm) in f.sorryDeclMods do
    if dm == expectedMod then
      fs := fs.push { key := s!"sorry_decl:{declName}", msg := s!"sorry detected in {declName} ({dm})" }

  if !f.entryWalked.contains u.short then
    fs := fs.push { key := s!"missing_entry_walk:{u.short}", msg := s!"Elements.BookI.Prop{u.num} was not audited by env probe" }

  for badAx in f.entryBadAxioms.getD u.short #[] do
    if badAx == "sorryAx" then
      fs := fs.push { key := s!"sorry_entry:{u.short}", msg := s!"sorryAx beneath {u.short}" }
    else
      fs := fs.push { key := s!"bad_ax:{badAx}", msg := s!"extra axiom outside lock for {u.short}: {badAx}" }

  for uf in f.releaseUnitFails.getD u.short #[] do
    if uf.cond == "L3" || uf.cond == "L4" || uf.cond == "L5" || uf.cond == "L6" then
      fs := fs.push { key := s!"release_i:{uf.cond}:{uf.ref}", msg := uf.msg }

  for (axName, mod) in f.declaredAxiomMods.toList do
    if mod == expectedMod then
      fs := fs.push { key := s!"decl_ax:{axName}", msg := s!"axiom {axName} declared in {expectedMod}" }

  if let some entry := f.freshByRef[u.short]? then
    let st := (valFieldStr? entry "status").getD ""
    let founds := (valField? entry "lean_foundations" >>= valList?).getD #[] |>.filterMap valStr?
    if st == "sketched" || st == "proved-pending" || founds.contains "sorryAx" then
      fs := fs.push { key := s!"status:{st}", msg := s!"{u.short} status is {st}" }
  else if f.factsOutcome.isPass && f.freshFacts?.isSome then
    fs := fs.push { key := "missing_entry", msg := s!"facts.json missing entry for {u.short}" }
  return CoreOut.ofLegacy fs

private def e04Causes : Array String := #[
  "build", "env_audit", "leanchecker", "sorry", "sorry_decl", "missing_entry_walk",
  "sorry_entry", "bad_ax", "release_i", "decl_ax", "status", "missing_entry"
]

def control : Control := {
  id := "E04"
  family := "edition"
  scope := "unit"
  control := "Kernel: proved, no sorry anywhere, leanchecker"
  redWhen := "any sorry or failure"
  upstream := "statement"
  release := "all"
  note := "Wrapped v1 prove kernel/sorry/leanchecker check"
  edges := #[{
    id := "prove_kernel"
    fromPats := #["statement:u"]
    toPat := "proof:u"
    check := "prove_kernel"
    status := .built
    order := 60
    note := "Lean kernel check; no sorryAx; axioms within lock; leanchecker --fresh"
  }]
  routes := #[{
    check := "prove_kernel"
    clean := "testdata/chain/clean"
    plant := "testdata/chain/bad-prove-kernel"
    target := "proof:I.1"
    key := "sorry:Elements.BookI.Prop01"
    keyPrefix := "sorry:"
  }]
  inputs := #["Elements/BookI/PropNN.lean"]
  causes := e04Causes
  legacyCauses := e04Causes
}

end V1.Controls.E04

/-! ## Adapter -/

namespace V1.Controls.E04

open V1.Chain
open V1.Controls

def facts (ctx : ChainCtx) (_u : BookIUnit) : Facts := {
  foundationBuildTimedOut := ctx.foundationBuildTimedOut
  foundationBuildOk := ctx.foundationBuildOk
  foundationBuildLog := ctx.foundationBuildLog
  timedOutMods := ctx.timedOutMods
  failedBuildMods := ctx.failedBuildMods
  builtModules := ctx.builtModules
  envAuditTimedOut := ctx.envAuditTimedOut
  envAuditErr? := ctx.envAuditErr?
  envAudit? := ctx.envAudit?
  buildOk := ctx.buildOk
  sorryMods := ctx.sorryMods
  sorryDeclMods := ctx.sorryDeclMods
  entryWalked := ctx.entryWalked
  entryBadAxioms := ctx.entryBadAxioms
  releaseUnitFails := ctx.releaseReport.unitFails
  declaredAxiomMods := ctx.declaredAxiomMods
  freshByRef := ctx.freshByRef
  factsOutcome := ctx.factsOutcome
  freshFacts? := ctx.freshFacts?
  kernel := ensureKernelChecked ctx
}

def checks : Array (String × EdgeCheckFn) := #[
  ("prove_kernel", leanUnitAdapter core facts)
]

end V1.Controls.E04

namespace V1.Chain

def checkProveKernel : EdgeCheckFn :=
  V1.Controls.leanUnitAdapter V1.Controls.E04.core V1.Controls.E04.facts

end V1.Chain
