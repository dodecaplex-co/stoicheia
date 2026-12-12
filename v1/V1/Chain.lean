import V1.Common
import V1.Reads
import V1.Chain.Types
import V1.Chain.Context
import V1.Chain.Checks
import V1.Chain.Controls
import V1.Release.Conditions

namespace V1.Chain

open V1.Release

def resolveLinksPath (tree : System.FilePath) (linksOpt? : Option System.FilePath) :
    IO (Except String System.FilePath) := do
  match linksOpt? with
  | some p =>
    if ← isRegularFile p then return .ok p
    else return .error s!"missing chain map: {p}"
  | none =>
    let mut cands := #[
      tree / "v1/chain/LINKS.toml",
      System.FilePath.mk "v1/chain/LINKS.toml",
      System.FilePath.mk "chain/LINKS.toml"
    ]
    let appCands ← try
      let app ← IO.appPath
      match app.parent with
      | some p1 =>
        let p2? := p1.parent
        let p3? := p2?.bind (·.parent)
        let p4? := p3?.bind (·.parent)
        pure (([some p1, p2?, p3?, p4?].filterMap id).map (· / "chain/LINKS.toml"))
      | none => pure []
    catch _ => pure []
    for ap in appCands do
      cands := cands.push ap
    for c in cands do
      if ← isRegularFile c then return .ok c
    return .error s!"missing chain map v1/chain/LINKS.toml (pass --links FILE)"

def formatSummaryLine (rep : ChainReport) : String :=
  let greens := (rep.nodes.filter (·.isGreen)).size
  let reds := rep.redNodeCount
  let tos := rep.timeoutNodeCount
  if rep.hasTimeout then
    let tStep := rep.firstTimeoutStep?.getD "step"
    let relLabel :=
      if reds > 0 then s!"RED + UNCHECKED: TIMEOUT (timeout:{tStep})"
      else s!"UNCHECKED: TIMEOUT (timeout:{tStep})"
    s!"chain: {rep.nodes.size} nodes, {greens} green, {reds} red, {tos} unchecked: timeout ({rep.missingEdgeCount} missing edges); release:v1 {relLabel}"
  else
    s!"chain: {rep.nodes.size} nodes, {greens} green, {reds} red ({rep.missingEdgeCount} missing edges); release:v1 {if rep.releaseGreen then "GREEN" else "RED"}"

def computeDynamicEdgeDeps (ctx : ChainCtx) : Std.HashMap String (Array String) := Id.run do
  let mut m : Std.HashMap String (Array String) := {}
  let pushUniq := fun (a : Array String) (x : String) => if a.contains x then a else a.push x
  let addCanon := fun (ownLean : String) (arr : Array String) (raw : String) =>
    match canonTreeRelPath raw with
    | .ok f => if !f.isEmpty && f != ownLean then pushUniq arr f else arr
    | .error _ => arr
  for u in ctx.units do
    let nn := pad2 u.num
    let ownLean := s!"Elements/BookI/Prop{nn}.lean"
    let recKey := s!"record_stamps@record:{u.short}"
    let targetRec := s!"record:{u.short}"
    let ownRefs := match ctx.freshByRef[u.short]? with
      | some ent => #[u.short] ++ ((valField? ent "attached" >>= valList?).getD #[] |>.filterMap valStr?)
      | none => #[u.short]
    let mut fileSet : Array String := #[]
    for r in ownRefs do
      let some ent := ctx.freshByRef[r]? | continue
      if let some steps := valField? ent "shared_steps" >>= valList? then
        for st in steps do
          if let some f := valFieldStr? st "file" then
            fileSet := addCanon ownLean fileSet f
      if let some inh := valField? ent "inherited" >>= valDict? then
        for (_, arrVal) in inh do
          if let some arr := valList? arrVal then
            for lem in arr do
              if let some f := valFieldStr? lem "file" then
                fileSet := addCanon ownLean fileSet f
    let mut upstream : Array String := #[]
    for rel in fileSet do
      for nd in ctx.fileToNodes.getD rel #[] do
        if nd != targetRec then
          upstream := pushUniq upstream nd
    if !upstream.isEmpty then
      m := m.insert recKey upstream
  return m

/-- gofaster8 b40run (B-40 spec part 3): the edges that judge with this run's controls report (`CoreIn.run?`), by edge
    id. Today B-40's `deferrals` alone: a `done` deferral is complete only when this run shows its control PRESENT and
    that control's edges green, and a deferred control shown PRESENT without one is refused (`shown_present`). -/
def runReportEdgeIds : Array String := #["deferrals"]

/-- The colour in this run of the edges among `edges` whose check is one of `checks`, read from `results` (the edges
    judged so far): `RED` when one failed (a finding other than a timeout) or is missing; else `UNRUN` when there is no
    such edge, or one timed out or has no result yet (it is judged later, as `release_gate` and the run-report edges
    are); else `GREEN`. -/
def runEdgeColour (edges : Array ConcreteEdge) (results : Std.HashMap String EdgeResult) (checks : Array String) :
    String := Id.run do
  let mine := edges.filter (fun e => checks.contains e.check)
  if mine.isEmpty then return "UNRUN"
  let mut unrun := false
  for e in mine do
    match results[e.key]? with
    | some .pass => pure ()
    | some .missing => return "RED"
    | some (.fail fs) =>
      if fs.isEmpty || fs.any (fun f => !f.key.startsWith "timeout:") then return "RED"
      unrun := true
    | some (.timeout _ _) => unrun := true
    | none =>
      if e.status == .missing then return "RED"
      unrun := true
  return if unrun then "UNRUN" else "GREEN"

/-- This run's controls facts (`CoreIn.run?`): one `RunControl` per entry of the controls report, in its order, with
    the entry's PRESENT proof (its `status`) and the colour of the edges its routes check (`runEdgeColour` over `edges`
    and `results`). The routes are the running checker's own control records (`controls`, by default `allControls`: the
    records a release run's report is proved from, since `proveReleaseControls` refuses a registry that differs from
    `v1 control emit controls`); an id with no record, or a control with no route, has no edge here (`UNRUN`). -/
def runControlsOf (rep : V1.Controls.X10.ControlsReport) (edges : Array ConcreteEdge)
    (results : Std.HashMap String EdgeResult) (controls : Array V1.Controls.Control := V1.Controls.allControls) :
    Array V1.Controls.RunControl :=
  rep.entries.map fun c =>
    let routeChecks := fun (ctl : V1.Controls.Control) => ctl.routes.map (·.check)
    let checks : Array String := ((controls.find? (fun ctl => ctl.id == c.id)).map routeChecks).getD #[]
    ({ id := c.id, presence := c.status, verdict := runEdgeColour edges results checks } : V1.Controls.RunControl)

/-- X10 part 7, INTERFACE part 10 (round 10): the release decision is evaluated last. Every other edge runs first,
    each actual invocation logged (`evaluateAllEdgesLogged`); then each `release_gate` edge is logged on entry and
    judged by X10's core with this run's partial chain report, the call log and the controls report
    (`ReleaseFacts.ofChainReport`). `v1 chain` and `v1 tag` both judge through this one function, so the tag adds
    nothing of its own (R522.4). gofaster8 b40run: given a controls report, the edges of `runReportEdgeIds` (B-40's
    `deferrals`) wait: every other edge but `release_gate` runs first, then they run with this run's controls facts
    (`CoreIn.run?`, `runControlsOf` the report and those results), then `release_gate`; given none, nothing waits and
    no edge gets facts (B-40 then refuses on `input_missing:current-run/controls-report`). Returns the results and the
    call log (gofaster5 N1 review, F1 06), in the order the edges ran. -/
def evaluateEdgesGateLast (ctx : ChainCtx) (topoNodes : Array String) (edges : Array ConcreteEdge)
    (allowDeferred : Bool := false) (controlsReport? : Option V1.Controls.X10.ControlsReport := none)
    (deferred : Array String := #[]) :
    IO (Std.HashMap String EdgeResult × Array (String × String)) := do
  let nonGate := edges.filter (·.id != "release_gate")
  let gates := edges.filter (·.id == "release_gate")
  let waits := fun (e : ConcreteEdge) => controlsReport?.isSome && runReportEdgeIds.contains e.id
  let (firstResults, log0) ← evaluateAllEdgesLogged ctx (nonGate.filter (fun e => !waits e)) allowDeferred
  let mut results := firstResults
  let mut log := log0
  if let some rep := controlsReport? then
    let later := nonGate.filter waits
    if !later.isEmpty then
      let facts := runControlsOf rep edges firstResults
      let runCtx : ChainCtx := { ctx with inputs := { ctx.inputs with run? := some facts } }
      let (laterResults, log1) ← evaluateAllEdgesLogged runCtx later allowDeferred
      results := laterResults.fold (fun (m : Std.HashMap String EdgeResult) k v => m.insert k v) results
      log := log ++ log1
  let partialReport := evaluateGraphDeferring deferred topoNodes nonGate results
  for ge in gates do
    if ge.status == .missing then
      results := results.insert ge.key EdgeResult.missing
    else
      log := log.push (ge.check, ge.key)
      let facts := { V1.Controls.X10.ReleaseFacts.ofChainReport partialReport controlsReport? (some log) with
        deferredEdgeIds := deferred }
      let out ← V1.Controls.X10.releaseGateCoreWith (V1.Controls.CoreIn.ofCtx ctx) facts
      results := results.insert ge.key (V1.Controls.toEdgeResult out)
  return (results, log)

/-- What a release run proves before it judges: given its controls work folder and `--at`, the lines to print and the
    controls report for `release_gate` (and, as facts, for the edges of `runReportEdgeIds`), or the run's bad input. -/
abbrev ControlsProver := System.FilePath → String →
  IO (Except String (Array String × Option V1.Controls.X10.ControlsReport))

/-- gofaster8 ctlreport (B-107 part 7; N1's module request 4): the one evaluation `v1 chain` and `v1 tag` take. A release
    run (`releaseRun`: a production `v1 chain --release`, a production `v1 tag` or `createTag`) first proves the running
    checker's controls in `ctlWork` (`prove`, by default `proveReleaseControls`) and judges every `release_gate` edge
    with that report, and the edges of `runReportEdgeIds` (B-40's `deferrals`) with the controls facts made from it
    (`evaluateEdgesGateLast`, gofaster8 b40run); any other run hands the gate none and those edges no facts, so in
    production X10 refuses on `report_absent:controls` and B-40 on `input_missing:current-run/controls-report`, and in
    a fixture each reads the fixture's `.v1-inputs/` shim (never in production). Returns the proof's lines, the report
    (for a base run to judge with the same one) and the edge results; `.error` is the run's bad input. -/
def evaluateRelease (ctx : ChainCtx) (topoNodes : Array String) (edges : Array ConcreteEdge) (allowDeferred : Bool)
    (releaseRun : Bool) (ctlWork : System.FilePath) (provedAt : String)
    (prove : ControlsProver := fun w a => proveReleaseControls w a) :
    IO (Except String (Array String × Option V1.Controls.X10.ControlsReport × Std.HashMap String EdgeResult)) := do
  let mut ctlLines : Array String := #[]
  let mut report? : Option V1.Controls.X10.ControlsReport := none
  if releaseRun then
    match ← prove ctlWork provedAt with
    | .ok (ls, r?) => ctlLines := ls; report? := r?
    | .error e => return .error e
  let deferred := if releaseRun then deferredEdgeIds conditions edges else #[]
  let (results, _) ← evaluateEdgesGateLast ctx topoNodes edges allowDeferred report? deferred
  return .ok (ctlLines, report?, results)

/-- A release run's `release_gate` findings, one line each, so a refusal names every reason (each control that is not
    `PRESENT` among them) and not only the node's first cause: `FINDING release:v1 release_gate [<key>]: <msg>`. -/
def gateFindingLines (edges : Array ConcreteEdge) (results : Std.HashMap String EdgeResult) : Array String := Id.run do
  let mut out : Array String := #[]
  for e in edges do
    if e.id == "release_gate" then
      if let some (.fail fs) := results[e.key]? then
        for f in fs do
          out := out.push s!"FINDING {e.toNode} {e.id} [{f.key}]: {f.msg}"
  return out

/-- The report and lines after the controls lines, one function for `v1 chain` and `v1 tag`: in a release run node
    colours leave out the edges the condition table defers (`deferredEdgeIds`, `evaluateGraphDeferring`), and the gate's
    findings and the deferred lines follow the node lines; the summary line is last. Any other run is evaluated and
    printed as without deferral. -/
def releaseReportLines (releaseRun : Bool) (topoNodes : Array String) (edges : Array ConcreteEdge)
    (results : Std.HashMap String EdgeResult) : ChainReport × Array String := Id.run do
  let deferred := if releaseRun then deferredEdgeIds conditions edges else #[]
  let report := evaluateGraphDeferring deferred topoNodes edges results
  let mut lines : Array String := #[]
  for ns in report.nodes do
    if ns.isGreen then
      lines := lines.push s!"GREEN {ns.node}"
    else if ns.isTimeout then
      let tStep := ns.timeoutStep?.getD "step"
      lines := lines.push s!"TIMEOUT {ns.node} timeout:{tStep} unchecked: timeout ({ns.cause?.getD "timeout"})"
    else
      lines := lines.push s!"RED {ns.node} {ns.cause?.getD "failed"}"
  if releaseRun then
    lines := lines ++ gateFindingLines edges results
    lines := lines ++ deferredLines conditions edges results
      (fun check => (V1.Controls.allControls.find? (fun c => c.routes.any (·.check == check))).map (·.id))
  lines := lines.push (formatSummaryLine report)
  return (report, lines)

/-- The controls proof's work folder of a run whose work folder is `work`: beside it, never inside the staged tree. -/
def controlsWorkDir (work : System.FilePath) : System.FilePath :=
  System.FilePath.mk (work.toString ++ "-controls")

private def chainTreeImpl (requireAll48 : Bool) (tree : System.FilePath)
    (baseOpt? linksOpt? heathOpt? workOpt? baseWorkOpt? baseLinksOpt? : Option System.FilePath := none)
    (timeoutMs? : Option Nat := none)
    (bindersOpt? : Option System.FilePath := none)
    (stepTimeouts : StepTimeouts := {})
    (inputOpts : InputOpts := {})
    (baseInputOpts? : Option InputOpts := none) :
    IO (Outcome × Array String) := do
  if !(← isPathDir tree) then
    return (.badInput, #[s!"not a directory: {tree}"])
  let work ← match workOpt? with
    | some w => pure w
    | none => defaultWorkDir tree
  if ← pathsOverlapOrSame tree work then
    return (.badInput, #[s!"work directory {work} overlaps source tree {tree}"])

  let linksPath ← match ← resolveLinksPath tree linksOpt? with
    | .ok p => pure p
    | .error e => return (.badInput, #[e])
  let linksSpecs ← match ← parseLinksToml linksPath with
    | .ok sp => pure sp
    | .error e => return (.badInput, #[e])
  -- E1 (hole 1): a production run judges only with the map the control files generate, edge for edge and in order;
  -- a fixture run (`--fixture`, `chainTreeFixture`) may use a deliberate test map (the derived contracts still hold).
  if requireAll48 then
    if let some d := V1.Controls.mapDrift linksSpecs then
      return (.badInput, #[s!"{linksPath}: chain map differs from the map the control files generate: {d} (a production run judges only with `v1 control emit links`)"])

  if let some base := baseOpt? then
    if !(← isPathDir base) then
      return (.badInput, #[s!"not a directory: {base}"])

  let allowDeferred := !requireAll48
  let ctx ← match ← buildChainCtx tree work heathOpt? requireAll48 timeoutMs? bindersOpt? stepTimeouts inputOpts with
    | .ok c => pure c
    | .error e => return (.badInput, #[e])

  let dynDeps := computeDynamicEdgeDeps ctx
  let (topoNodes, concreteEdges) ← match expandGraph linksSpecs ctx.units dynDeps true allowDeferred with
    | .ok g => pure g
    | .error e => return (.badInput, #[s!"{linksPath}: {e}"])

  -- gofaster8 ctlreport: a production run given `--release` is a release run: it proves the running checker's controls
  -- first and `release_gate` judges with that report (`evaluateRelease`), B-40's `deferrals` with the facts made from
  -- it (gofaster8 b40run); a fixture run (`--fixture`) never does.
  let releaseRun := requireAll48 && inputOpts.release?.isSome
  let ctlWork := controlsWorkDir work
  if releaseRun then
    if ← pathsOverlapOrSame tree ctlWork then
      return (.badInput, #[s!"controls work directory {ctlWork} overlaps source tree {tree}"])
  let (ctlLines, controlsReport?, edgeResults) ← match ← evaluateRelease ctx topoNodes concreteEdges allowDeferred
      releaseRun ctlWork (inputOpts.at?.getD "") with
    | .ok r => pure r
    | .error e => return (.badInput, #[e])
  let (report, runLines) := releaseReportLines releaseRun topoNodes concreteEdges edgeResults

  let mut lines : Array String := ctlLines ++ runLines

  let mut baseTimeoutStep? : Option String := none
  if let some base := baseOpt? then
    let baseWork ← match baseWorkOpt? with
      | some bw => pure bw
      | none => match workOpt? with
        | some w => pure (System.FilePath.mk (w.toString ++ "-base"))
        | none => defaultWorkDir base
    if ← pathsOverlapOrSame base baseWork then
      return (.badInput, #[s!"base work directory {baseWork} overlaps base tree {base}"])
    if ← pathsOverlapOrSame baseWork work then
      return (.badInput, #[s!"base work directory {baseWork} overlaps work directory {work}"])

    let baseLinksPath ← match baseLinksOpt? with
      | some bl =>
        if ← isRegularFile bl then pure bl
        else return (.badInput, #[s!"missing base chain map: {bl}"])
      | none =>
        let candidate := base / "v1/chain/LINKS.toml"
        if linksOpt?.isNone && (← isRegularFile candidate) then pure candidate
        else pure linksPath
    let baseSpecs ← match ← parseLinksToml baseLinksPath with
      | .ok sp => pure sp
      | .error e => return (.badInput, #[e])

    let baseCtx ← match ← buildChainCtx base baseWork heathOpt? requireAll48 timeoutMs? bindersOpt? stepTimeouts
        (baseInputOpts?.getD inputOpts) with
      | .ok c => pure c
      | .error e => return (.badInput, #[e])
    let baseDynDeps := computeDynamicEdgeDeps baseCtx
    let (baseTopoNodes, baseEdges) ← match expandGraph baseSpecs baseCtx.units baseDynDeps true allowDeferred with
      | .ok g => pure g
      | .error e => return (.badInput, #[s!"{baseLinksPath}: {e}"])
    -- gofaster8 ctlreport: the report proves the running checker's controls, the same for both trees, so a release
    -- run's base is judged with it too (the comparison then shows what the trees change, not the report's absence).
    let baseDeferred := if releaseRun then deferredEdgeIds conditions baseEdges else #[]
    let (baseResults, _) ← evaluateEdgesGateLast baseCtx baseTopoNodes baseEdges allowDeferred controlsReport? baseDeferred
    let baseReport := evaluateGraphDeferring baseDeferred baseTopoNodes baseEdges baseResults

    if baseReport.hasTimeout then
      let bt := baseReport.firstTimeoutStep?.getD "step"
      baseTimeoutStep? := some bt
      lines := lines.push s!"TIMEOUT base timeout:{bt} unchecked: timeout (base tree evaluation timed out)"
    else if report.hasTimeout then
      let ht := report.firstTimeoutStep?.getD "step"
      lines := lines.push s!"TIMEOUT cascade timeout:{ht} unchecked: timeout (head tree evaluation timed out)"
    else
      let mut unionNodes : Array String := topoNodes
      let mut headSeen : Std.HashSet String := {}
      for n in topoNodes do headSeen := headSeen.insert n
      let mut baseOnly : Array String := #[]
      for n in baseTopoNodes do
        if !headSeen.contains n then
          headSeen := headSeen.insert n
          baseOnly := baseOnly.push n
      unionNodes := unionNodes ++ (baseOnly.qsort nodeSortLT)

      -- E1 (hole 7): an input node that is also a graph node (once an edge reads it) is compared as a graph node.
      let merge := fun (c : ChainCtx) => c.inputDigests.fold (fun (m : Std.HashMap String (Array (String × String))) k v => m.insert k v) c.nodeDigests
      let touched := diffDigestNodes (merge baseCtx) (merge ctx) unionNodes
      let cascade := computeCascade baseReport report touched
      -- E1 (hole 7): the digest-only input nodes (policy, the evidence packet's nodes), beside the graph's.
      let mut inputNodes : Array String := #[]
      for nd in (ctx.inputDigests.toList.map (·.1)).toArray ++ (baseCtx.inputDigests.toList.map (·.1)).toArray do
        if !headSeen.contains nd && !inputNodes.contains nd then inputNodes := inputNodes.push nd
      let inputTouched := diffDigestNodes (merge baseCtx) (merge ctx) (inputNodes.qsort nodeSortLT)
      for (nd, keys) in cascade.touched do
        lines := lines.push s!"TOUCHED {nd} ({String.intercalate ", " keys.toList})"
      for (nd, keys) in inputTouched do
        lines := lines.push s!"TOUCHED {nd} ({String.intercalate ", " keys.toList})"
      for (nd, cause) in cascade.turnedRed do
        lines := lines.push s!"TURNED_RED {nd} {cause}"
      for nd in cascade.turnedGreen do
        lines := lines.push s!"TURNED_GREEN {nd}"
      for (nd, cause) in cascade.newFindings do
        lines := lines.push s!"NEW_FINDING {nd} {cause}"
      for nd in cascade.removedNodes do
        lines := lines.push s!"REMOVED {nd}"
      for nd in cascade.addedNodes do
        lines := lines.push s!"ADDED {nd}"
      let extraNew := if cascade.newFindings.isEmpty then "" else s!" (+{cascade.newFindings.size} new findings)"
      lines := lines.push s!"changed: +{cascade.turnedRed.size} red, -{cascade.turnedGreen.size} red{extraNew}"

  let outcome :=
    if report.hasTimeout && report.redNodeCount == 0 then
      Outcome.timeout (report.firstTimeoutStep?.getD "step")
    else if let some bt := baseTimeoutStep? then
      if report.redNodeCount == 0 then Outcome.timeout bt else Outcome.fail
    else if report.releaseGreen then
      Outcome.pass
    else
      Outcome.fail
  return (outcome, lines)

def chainTree (tree : System.FilePath)
    (baseOpt? linksOpt? heathOpt? workOpt? baseWorkOpt? baseLinksOpt? : Option System.FilePath := none)
    (timeoutMs? : Option Nat := none)
    (bindersOpt? : Option System.FilePath := none)
    (stepTimeouts : StepTimeouts := {})
    (inputOpts : InputOpts := {})
    (baseInputOpts? : Option InputOpts := none) :
    IO (Outcome × Array String) :=
  chainTreeImpl true tree baseOpt? linksOpt? heathOpt? workOpt? baseWorkOpt? baseLinksOpt? timeoutMs? bindersOpt? stepTimeouts
    inputOpts baseInputOpts?

def chainTreeFixture (tree : System.FilePath)
    (baseOpt? linksOpt? heathOpt? workOpt? baseWorkOpt? baseLinksOpt? : Option System.FilePath := none)
    (timeoutMs? : Option Nat := none)
    (bindersOpt? : Option System.FilePath := none)
    (stepTimeouts : StepTimeouts := {})
    (inputOpts : InputOpts := {})
    (baseInputOpts? : Option InputOpts := none) :
    IO (Outcome × Array String) :=
  chainTreeImpl false tree baseOpt? linksOpt? heathOpt? workOpt? baseWorkOpt? baseLinksOpt? timeoutMs? bindersOpt? stepTimeouts
    inputOpts baseInputOpts?

private structure ChainCliArgs where
  tree? : Option System.FilePath := none
  base? : Option System.FilePath := none
  links? : Option System.FilePath := none
  baseLinks? : Option System.FilePath := none
  heath? : Option System.FilePath := none
  work? : Option System.FilePath := none
  baseWork? : Option System.FilePath := none
  binders? : Option System.FilePath := none
  controlsMode : Bool := false
  controlsFile? : Option System.FilePath := none
  /-- E1: the inputs from outside the tree (INTERFACE part 8), and the base's own (hole 7). -/
  inputs : InputOpts := {}
  baseInputs : InputOpts := {}
  baseInputsGiven : Bool := false
  /-- E1: the one-unit fixture mode `chainTreeFixture` uses (the before/after judge runs fixtures with it). -/
  fixture : Bool := false

private def parseChainArgs (args : List String) : Except String ChainCliArgs := do
  let mut out : ChainCliArgs := {}
  let mut rest := args
  let fp := fun (s : String) => some (System.FilePath.mk s)
  while !rest.isEmpty do
    match rest with
    | "--base" :: d :: rs => out := { out with base? := some (System.FilePath.mk d) }; rest := rs
    | "--links" :: f :: rs => out := { out with links? := some (System.FilePath.mk f) }; rest := rs
    | "--base-links" :: f :: rs => out := { out with baseLinks? := some (System.FilePath.mk f) }; rest := rs
    | "--heath" :: d :: rs => out := { out with heath? := some (System.FilePath.mk d) }; rest := rs
    | "--work" :: d :: rs => out := { out with work? := some (System.FilePath.mk d) }; rest := rs
    | "--base-work" :: d :: rs => out := { out with baseWork? := some (System.FilePath.mk d) }; rest := rs
    | "--binders" :: f :: rs => out := { out with binders? := some (System.FilePath.mk f) }; rest := rs
    | "--controls" :: rs => out := { out with controlsMode := true }; rest := rs
    | "--controls-file" :: f :: rs => out := { out with controlsMode := true, controlsFile? := some (System.FilePath.mk f) }; rest := rs
    | "--fixture" :: rs => out := { out with fixture := true }; rest := rs
    | "--evidence" :: d :: rs => out := { out with inputs.evidence? := fp d }; rest := rs
    | "--policy" :: d :: rs => out := { out with inputs.policy? := fp d }; rest := rs
    | "--at" :: t :: rs => out := { out with inputs.at? := some t }; rest := rs
    | "--release" :: r :: rs => out := { out with inputs.release? := some r }; rest := rs
    | "--base-no-heath" :: rs =>
      out := { out with baseInputs.absentInputs := out.baseInputs.absentInputs.push "--heath", baseInputsGiven := true }; rest := rs
    | "--base-no-evidence" :: rs =>
      out := { out with baseInputs.absentInputs := out.baseInputs.absentInputs.push "--evidence", baseInputsGiven := true }; rest := rs
    | "--base-no-policy" :: rs =>
      out := { out with baseInputs.absentInputs := out.baseInputs.absentInputs.push "--policy", baseInputsGiven := true }; rest := rs
    | "--base-no-at" :: rs =>
      out := { out with baseInputs.absentInputs := out.baseInputs.absentInputs.push "--at", baseInputsGiven := true }; rest := rs
    | "--base-heath" :: d :: rs => out := { out with baseInputs.heath? := fp d, baseInputsGiven := true }; rest := rs
    | "--base-evidence" :: d :: rs => out := { out with baseInputs.evidence? := fp d, baseInputsGiven := true }; rest := rs
    | "--base-policy" :: d :: rs => out := { out with baseInputs.policy? := fp d, baseInputsGiven := true }; rest := rs
    | "--base-at" :: t :: rs => out := { out with baseInputs.at? := some t, baseInputsGiven := true }; rest := rs
    | "--base-release" :: r :: rs => out := { out with baseInputs.release? := some r, baseInputsGiven := true }; rest := rs
    | flag :: _ =>
      if flag.startsWith "-" then throw s!"unknown option: {flag}"
      else
        if out.tree?.isNone then out := { out with tree? := some (System.FilePath.mk flag) }; rest := rest.tail!
        else throw s!"unexpected extra positional argument: {flag}"
    | [] => break
  return out

def runChain (args : List String) : IO UInt32 := do
  let parsed ← match parseChainArgs args with
    | .ok x => pure x
    | .error e =>
      eprintln e
      return Outcome.badInput.exitCode
  if parsed.controlsMode then
    let (o, lines) ← verifyControls parsed.tree? parsed.controlsFile? parsed.links? parsed.work? true
    for ln in lines do IO.println ln
    return o.exitCode
  else
    let tree := parsed.tree?.getD (System.FilePath.mk ".")
    let inputs := { parsed.inputs with heath? := parsed.heath? }
    -- E1 (hole 7): the base run's outside inputs: each `--base-<x>` given, else the head's (as FIX5 did for --heath).
    let b := parsed.baseInputs
    for (name, given) in #[("--heath", b.heath?.isSome), ("--evidence", b.evidence?.isSome),
        ("--policy", b.policy?.isSome), ("--at", b.at?.isSome)] do
      if b.absentInputs.contains name && given then
        eprintln s!"base input {name}: both provided and explicitly absent"
        return Outcome.badInput.exitCode
    let baseInputs? : Option InputOpts :=
      if parsed.baseInputsGiven then
        some { inputs with
          heath? := if b.absentInputs.contains "--heath" then none else b.heath? <|> inputs.heath?
          evidence? := if b.absentInputs.contains "--evidence" then none else b.evidence? <|> inputs.evidence?
          policy? := if b.absentInputs.contains "--policy" then none else b.policy? <|> inputs.policy?
          at? := if b.absentInputs.contains "--at" then none else b.at? <|> inputs.at?
          release? := b.release? <|> inputs.release?
          absentInputs := b.absentInputs }
      else none
    let (o, lines) ←
      if parsed.fixture then
        chainTreeFixture tree parsed.base? parsed.links? parsed.heath? parsed.work? parsed.baseWork? parsed.baseLinks?
          none parsed.binders? {} inputs baseInputs?
      else
        chainTree tree parsed.base? parsed.links? parsed.heath? parsed.work? parsed.baseWork? parsed.baseLinks?
          none parsed.binders? {} inputs baseInputs?
    for ln in lines do IO.println ln
    return o.exitCode

end V1.Chain
