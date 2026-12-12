import V1.Tag
import V1.Chain
import V1.Controls.Core
import V1.Controls.Adapt
import V1.Controls.Registry
import V1.Controls.X10

/-! I1 step 34 (n1rev/review/PORT.md 2): N1's Tag.lean, second part: the release decision (`tagDecisionFile`,
    `tagRelease`) and `v1 tag` (`legacyTagFlags`, `runTag`), apart from `V1/Tag.lean` so that B-04's import of
    `V1.Tag` makes no cycle. With review fix 06 (F1): `tagRelease` judges through `V1.Chain.evaluateEdgesGateLast`, the
    one function `v1 chain` also uses; since gofaster8 ctlreport through `V1.Chain.evaluateRelease`, which first proves
    the running checker's controls for the gate, as `v1 chain --release` does. -/

namespace V1

/-- R522.4: evaluate X10's release decision directly at file level (adding nothing of its own). -/
def tagDecisionFile (tree : System.FilePath) (inputOpts : V1.Chain.InputOpts)
    (facts : V1.Controls.X10.ReleaseFacts := {}) : IO (Outcome × Array String) := do
  let inp ← match ← V1.Controls.CoreIn.load tree inputOpts with
    | .ok i => pure i
    | .error e => return (.badInput, #[e])
  let out ← V1.Controls.X10.releaseGateCoreWith inp facts
  let mut lines : Array String := #[]
  for f in out.findings do
    lines := lines.push s!"RED release:v1 release_gate [{f.key}]: {f.msg}"
  for t in out.timeouts do
    lines := lines.push s!"TIMEOUT release:v1 release_gate timeout:{t.step}: {t.msg}"
  match out.verdict with
  | .pass =>
    lines := lines.push "GREEN release:v1"
    return (.pass, lines)
  | .timeout =>
    let step := (out.timeouts[0]?.map (·.step)).getD "step"
    return (.timeout step, lines)
  | .fail =>
    return (.fail, lines)

/-- R522.4: `v1 tag` calls the chain + X10 release decision and adds nothing of its own.
    In production it is a release run (gofaster8 ctlreport): it first proves the running checker's controls
    (`V1.Chain.proveReleaseControls`, as `v1 chain --release` does), then evaluates every non-`release_gate` edge,
    records the real invocation call log (including entry to `release_gate`), passes the partial chain report and that
    controls report into `X10.releaseGateCoreWith` (`V1.Chain.evaluateRelease`), and evaluates `release:v1`; its lines
    name every finding of the gate. No caller hands it a report: in a fixture run (`fixtureMode`, tests only; `v1 tag`
    has none) X10 reads the fixture's shim. -/
def tagRelease (tree : System.FilePath) (inputOpts : V1.Chain.InputOpts)
    (workOpt? : Option System.FilePath := none)
    (linksOpt? : Option System.FilePath := none)
    (bindersOpt? : Option System.FilePath := none) :
    IO (Outcome × Array String) := do
  if !(← isPathDir tree) then
    return (.badInput, #[s!"not a directory: {tree}"])
  let work ← match workOpt? with
    | some w => pure w
    | none => defaultWorkDir tree
  if ← pathsOverlapOrSame tree work then
    return (.badInput, #[s!"work directory {work} overlaps source tree {tree}"])
  let linksPath ← match ← V1.Chain.resolveLinksPath tree linksOpt? with
    | .ok p => pure p
    | .error e => return (.badInput, #[e])
  let linksSpecs ← match ← V1.Chain.parseLinksToml linksPath with
    | .ok sp => pure sp
    | .error e => return (.badInput, #[e])
  let requireAll48 := !inputOpts.fixtureMode
  if requireAll48 then
    if let some d := V1.Controls.mapDrift linksSpecs then
      return (.badInput, #[s!"{linksPath}: chain map differs from the map the control files generate: {d}"])
  let allowDeferred := inputOpts.fixtureMode
  let ctx ← match ← V1.Chain.buildChainCtx tree work inputOpts.heath? requireAll48 inputOpts.timeoutMs?
      bindersOpt? inputOpts.stepTimeouts inputOpts with
    | .ok c => pure c
    | .error e => return (.badInput, #[e])
  let dynDeps := V1.Chain.computeDynamicEdgeDeps ctx
  let (topoNodes, concreteEdges) ← match V1.Chain.expandGraph linksSpecs ctx.units dynDeps true allowDeferred with
    | .ok g => pure g
    | .error e => return (.badInput, #[s!"{linksPath}: {e}"])
  let ctlWork := V1.Chain.controlsWorkDir work
  if requireAll48 then
    if ← pathsOverlapOrSame tree ctlWork then
      return (.badInput, #[s!"controls work directory {ctlWork} overlaps source tree {tree}"])
  let (ctlLines, _, finalResults) ← match ← V1.Chain.evaluateRelease ctx topoNodes concreteEdges allowDeferred
      requireAll48 ctlWork (inputOpts.at?.getD "") with
    | .ok r => pure r
    | .error e => return (.badInput, #[e])
  let (report, runLines) := V1.Chain.releaseReportLines requireAll48 topoNodes concreteEdges finalResults
  let lines := ctlLines ++ runLines
  return (outcomeOf report, lines)
where
  outcomeOf (report : V1.Chain.ChainReport) : Outcome :=
    if report.hasTimeout && report.redNodeCount == 0 then
      Outcome.timeout (report.firstTimeoutStep?.getD "step")
    else if report.releaseGreen then Outcome.pass
    else Outcome.fail

/-- The flags of the retired legacy tag path (`tagTree`: its own cut, prove, agree, reads, scan, score and owner word,
    never the chain and never X10). `v1 tag` refuses them (R522.4; gofaster4 TRIAGE T23). -/
private def legacyTagFlags : Array String :=
  #["--config", "--include", "--names", "--allow", "--owner-word", "--unit-reads", "--gate", "--read", "--cut-out"]

/-- R522.4: `v1 tag` calls the release decision (`tagRelease`: the running checker's controls proved, the chain, then
    X10's `release_gate` on the chain report, the call log and the controls report) and adds nothing of its own. It
    has one path: no legacy `tagTree` route (by its flags or by a `tag-inputs.toml` the judged tree carries) and no
    fixture mode (the judged tree's `.v1-inputs/` never stands in for the engine's controls report, the running
    checker's digests or the outside inputs; GATE-B 1). Fixtures are proved with `v1 control prove` and
    `v1 chain --fixture`, never through the tag. -/
def runTag (args : List String) : IO UInt32 := do
  let mut tree? : Option System.FilePath := none
  let mut heath? : Option System.FilePath := none
  let mut work? : Option System.FilePath := none
  let mut links? : Option System.FilePath := none
  let mut binders? : Option System.FilePath := none
  let mut evidence? : Option System.FilePath := none
  let mut policy? : Option System.FilePath := none
  let mut at? : Option String := none
  let mut release? : Option String := none
  let mut rest := args
  while !rest.isEmpty do
    match rest with
    | "--heath" :: d :: xs => heath? := some d; rest := xs
    | "--work" :: d :: xs => work? := some d; rest := xs
    | "--links" :: f :: xs => links? := some f; rest := xs
    | "--binders" :: f :: xs => binders? := some f; rest := xs
    | "--evidence" :: d :: xs => evidence? := some d; rest := xs
    | "--policy" :: d :: xs => policy? := some d; rest := xs
    | "--at" :: t :: xs => at? := some t; rest := xs
    | "--release" :: r :: xs => release? := some r; rest := xs
    | "--fixture" :: _ =>
      return ← printSummary "tag" .badInput
        "R522.4: v1 tag has no fixture mode (the judged tree's .v1-inputs/ never stands in for the engine's reports or the outside inputs); prove fixtures with v1 control prove or v1 chain --fixture"
    | a :: xs =>
      if legacyTagFlags.contains a then
        return ← printSummary "tag" .badInput
          s!"R522.4: {a} belongs to the retired legacy tag path (tagTree); v1 tag calls the release decision only: v1 tag TREE --evidence DIR --policy DIR --at ISO [--release v1]"
      if a.startsWith "-" || tree?.isSome then
        return ← printSummary "tag" .badInput s!"unexpected argument: {a}"
      tree? := some a
      rest := xs
    | [] => break
  let some tree := tree?
    | return ← printSummary "tag" .badInput "usage: v1 tag TREE --evidence DIR --policy DIR --at ISO [--release v1] [--heath DIR] [--links FILE] [--work DIR] [--binders FILE]"
  if !(← isPathDir tree) then
    return ← printSummary "tag" .badInput s!"not a directory: {tree}"
  let opts : V1.Chain.InputOpts := {
    heath? := heath?, evidence? := evidence?, policy? := policy?,
    at? := at?, release? := release?, fixtureMode := false
  }
  let (o, lines) ← tagRelease tree opts work? links? binders?
  for ln in lines do IO.println ln
  return o.exitCode

end V1
