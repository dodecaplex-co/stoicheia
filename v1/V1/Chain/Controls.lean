import V1.Common
import V1.Reads
import V1.Chain.Types
import V1.Chain.Context
import V1.Chain.Checks

namespace V1.Chain

def chainControlsSchema : String := "stoicheia.chain-controls/1"

def requiredControlIds : Array String := V1.Controls.allControls.map (·.id)

structure ControlRoute where
  check : String
  cleanFixture : String
  plantFixture : String
  expectTarget : String
  expectKey : String := ""
  expectKeyPrefix : String := ""
  tier : String := ""
  deriving Repr, Inhabited

structure ControlPlantSpec where
  check : String
  fixture : String
  target : String
  key : String
  tier : String
  deriving Repr, Inhabited

structure ControlSpec where
  id : String
  family : String
  scope : String
  control : String
  redWhen : String
  upstream : String
  release : String
  routes : Array ControlRoute
  note : String
  folds : Array String := #[]
  plants : Array ControlPlantSpec := #[]
  /-- B-107 part 3: the control's author, the `author` field P05 reads from the same `CONTROLS.toml`; empty when the
      registry records none (today `v1 control emit controls` writes none, so X10 refuses each such control as
      `unreviewed`). -/
  author : String := ""
  /-- R765.7 (`V1/Carry.lean`): a carried control's `carried_by` and `carry_reason`; empty for every other. -/
  carriedBy : String := ""
  carryReason : String := ""
  deriving Repr, Inhabited

private def parseRouteTable (p : System.FilePath) (ctrlId : String) (v : Base.Value) :
    Except String ControlRoute := do
  match valDict? v with
  | none => throw s!"{p}: {ctrlId} route entry is not a table"
  | some _ =>
    pure {
      check := (valFieldStr? v "check").getD "",
      cleanFixture := (valFieldStr? v "clean_fixture").getD "",
      plantFixture := (valFieldStr? v "plant_fixture").getD "",
      expectTarget := (valFieldStr? v "expect_target").getD "",
      expectKey := (valFieldStr? v "expect_key").getD "",
      expectKeyPrefix := (valFieldStr? v "expect_key_prefix").getD ""
      tier := (valFieldStr? v "tier").getD ""
    }

def parseControlsToml (p : System.FilePath) : IO (Except String (Array ControlSpec)) := do
  if !(← isRegularFile p) then
    return .error s!"missing control registry: {p}"
  let txt ← match ← readUtf8File p with
    | .ok s => pure s
    | .error e => return .error e
  let doc ← match parseTomlStr txt with
    | .ok v => pure v
    | .error e => return .error s!"{p}: {e}"
  let schema := (valFieldStr? doc "schema").getD ""
  if schema != chainControlsSchema then
    return .error s!"{p}: missing or unsupported schema '{schema}' (expected '{chainControlsSchema}')"
  let some arr := valField? doc "control" >>= valList?
    | return .error s!"{p}: missing [[control]] array"
  if arr.isEmpty then
    return .error s!"{p}: [[control]] array cannot be empty"
  let mut seenIds : Std.HashSet String := {}
  let mut out : Array ControlSpec := #[]
  for idx in [:arr.size] do
    let cv := arr[idx]!
    let some id := valFieldStr? cv "id"
      | return .error s!"{p}: control[{idx}] missing string 'id'"
    if id.isEmpty then
      return .error s!"{p}: control[{idx}] has empty 'id'"
    if seenIds.contains id then
      return .error s!"{p}: duplicate control id '{id}'"
    seenIds := seenIds.insert id

    let mut routes : Array ControlRoute := #[]
    if let some routeVals := valField? cv "route" >>= valList? then
      if routeVals.isEmpty then
        return .error s!"{p}: {id} has empty [[control.route]] list"
      for rv in routeVals do
        match parseRouteTable p id rv with
        | .ok rt =>
          if rt.check.isEmpty then
            return .error s!"{p}: {id} route missing 'check'"
          routes := routes.push rt
        | .error e => return .error e
    else
      let chk := (valFieldStr? cv "check").getD ""
      if !chk.isEmpty then
        routes := routes.push {
          check := chk,
          cleanFixture := (valFieldStr? cv "clean_fixture").getD "",
          plantFixture := (valFieldStr? cv "plant_fixture").getD "",
          expectTarget := (valFieldStr? cv "expect_target").getD "",
          expectKey := (valFieldStr? cv "expect_key").getD "",
          expectKeyPrefix := (valFieldStr? cv "expect_key_prefix").getD ""
          tier := (valFieldStr? cv "tier").getD ""
        }

    let mut folds : Array String := #[]
    if let some fv := valField? cv "folds" then
      let some xs := valList? fv | return .error s!"{p}: {id}: folds is not an array"
      for x in xs do
        let some s := valStr? x | return .error s!"{p}: {id}: folds contains a non-string"
        folds := folds.push s
    let mut plants : Array ControlPlantSpec := #[]
    if let some pv := valField? cv "plant" then
      let some xs := valList? pv | return .error s!"{p}: {id}: plant is not an array"
      for x in xs do
        let some check := valFieldStr? x "check" | return .error s!"{p}: {id}: plant missing check"
        let some fixture := valFieldStr? x "fixture" | return .error s!"{p}: {id}: plant missing fixture"
        let some target := valFieldStr? x "expect_target" | return .error s!"{p}: {id}: plant missing target"
        let some key := valFieldStr? x "expect_key" | return .error s!"{p}: {id}: plant missing key"
        let some tier := valFieldStr? x "tier" | return .error s!"{p}: {id}: plant missing tier"
        plants := plants.push { check, fixture, target, key, tier }
    out := out.push {
      id, folds, plants
      family := (valFieldStr? cv "family").getD ""
      scope := (valFieldStr? cv "scope").getD ""
      control := (valFieldStr? cv "control").getD ""
      redWhen := (valFieldStr? cv "red_when").getD ""
      upstream := (valFieldStr? cv "upstream").getD ""
      release := (valFieldStr? cv "release").getD ""
      routes
      note := (valFieldStr? cv "note").getD ""
      author := (valFieldStr? cv "author").getD ""
      carriedBy := (valFieldStr? cv "carried_by").getD ""
      carryReason := (valFieldStr? cv "carry_reason").getD ""
    }
  return .ok out

def resolveControlsPath (tree? controlsOpt? : Option System.FilePath) :
    IO (Except String System.FilePath) := do
  match controlsOpt? with
  | some p =>
    if ← isRegularFile p then return .ok p
    else return .error s!"missing control registry: {p}"
  | none =>
    let mut cands : Array System.FilePath := #[]
    if let some tree := tree? then
      cands := cands.push (tree / "v1/chain/CONTROLS.toml")
    cands := cands.push (System.FilePath.mk "v1/chain/CONTROLS.toml")
    cands := cands.push (System.FilePath.mk "chain/CONTROLS.toml")
    let appCands ← try
      let app ← IO.appPath
      match app.parent with
      | some p1 =>
        let p2? := p1.parent
        let p3? := p2?.bind (·.parent)
        let p4? := p3?.bind (·.parent)
        pure (([some p1, p2?, p3?, p4?].filterMap id).map (· / "chain/CONTROLS.toml"))
      | none => pure []
    catch _ => pure []
    for ap in appCands do
      cands := cands.push ap
    for c in cands do
      if ← isRegularFile c then return .ok c
    return .error "missing control registry v1/chain/CONTROLS.toml (pass --controls-file FILE)"

private def resolveFixtureCandidates (ctrlPath : System.FilePath) (rel : String) :
    IO (Option System.FilePath) := do
  let p := System.FilePath.mk rel
  if p.isAbsolute then
    return if ← isPathDir p then some p else none
  let realCtrl ← try IO.FS.realPath ctrlPath catch _ => pure ctrlPath
  let mut bases : Array System.FilePath := #[]
  if let some p1 := realCtrl.parent then
    bases := bases.push p1
    if let some p2 := p1.parent then
      bases := bases.push p2
      if let some p3 := p2.parent then
        bases := bases.push p3
  bases := bases.push (System.FilePath.mk ".")
  for b in bases do
    let cand := b / p
    if ← isPathDir cand then return some cand
  return none

private def fixtureWorkSubdir (workRoot fixDir : System.FilePath) : IO System.FilePath := do
  let realFix ← try IO.FS.realPath fixDir catch _ => pure fixDir
  let h := String.ofList ((Base.Sha256.digest realFix.toString.toUTF8).toList.take 12)
  return workRoot / s!"ctrl-{h}"

private def isPrereqControlFindingKey (k : String) : Bool :=
  V1.Controls.isPrerequisiteFindingKey k

private def timeoutStepFromCtrlKey (k : String) : String :=
  let rest := if k.startsWith "timeout:" then String.ofList (k.toList.drop 8) else k
  match rest.splitOn ":" with
  | s :: _ => if s.isEmpty then "step" else s
  | [] => "step"

private def evalRouteOnFixture
    (ctxCache : Std.HashMap String (Except String ChainCtx))
    (linksSpecs : Array EdgeSpec)
    (route : ControlRoute)
    (isPlant : Bool)
    (fixDir workRoot : System.FilePath)
    (timeoutMs? : Option Nat := none)
    (stepTimeouts : StepTimeouts := {}) :
    IO (Except String EdgeResult × Std.HashMap String (Except String ChainCtx)) := do
  let realFix ← try IO.FS.realPath fixDir catch _ => pure fixDir
  let key := realFix.toString
  let fixLabel := if isPlant then route.plantFixture else route.cleanFixture
  let (ctxRes, cache') ← match ctxCache[key]? with
    | some cached => pure (cached, ctxCache)
    | none => do
      let fw ← fixtureWorkSubdir workRoot fixDir
      let res ← buildChainCtx fixDir fw none false timeoutMs? none stepTimeouts
      pure (res, ctxCache.insert key res)
  let ctx ← match ctxRes with
    | .ok c => pure c
    | .error e => return (.error s!"fixture {fixLabel} context error: {e}", cache')
  if !isPlant && ctx.buildTimedOut then
    return (.ok (.timeout "build" "timeout: lake build exceeded time limit"), cache')
  if !isPlant && ctx.envAuditTimedOut then
    return (.ok (.timeout "env_audit" (ctx.envAuditErr?.getD "timeout: chain env probe exceeded time limit")), cache')
  if !isPlant && ctx.envAuditErr?.isSome then
    return (.error s!"clean fixture {fixLabel} env_audit failed: {ctx.envAuditErr?.getD ""}", cache')
  let (_, concreteEdges) ← match expandGraph linksSpecs ctx.units {} false false with
    | .ok g => pure g
    | .error e => return (.error s!"graph expand failed: {e}", cache')
  let targetEdges := concreteEdges.filter fun ce =>
    ce.check == route.check && ce.status == .built &&
    (route.expectTarget.isEmpty || ce.toNode == route.expectTarget)
  if targetEdges.isEmpty then
    return (.error s!"no matching built edge for '{route.check}' (target '{route.expectTarget}')", cache')
  let resMap ← evaluateAllEdges ctx targetEdges false
  let mut fails : Array Finding := #[]
  let mut firstTimeout? : Option (String × String) := none
  for ce in targetEdges do
    match resMap[ce.key]? with
    | some .pass => pure ()
    | some (.fail fs) => fails := fails ++ fs
    | some (.timeout step msg) =>
      if firstTimeout?.isNone then firstTimeout? := some (step, msg)
    | some .missing => fails := fails.push { key := ce.key, msg := s!"{ce.key}: missing" }
    | none => fails := fails.push { key := ce.key, msg := s!"{ce.key}: no result" }
  if !fails.isEmpty then
    if let some (step, msg) := firstTimeout? then
      fails := fails.push { key := s!"timeout:{step}", msg }
    return (.ok (.fail fails), cache')
  else if let some (step, msg) := firstTimeout? then
    return (.ok (.timeout step msg), cache')
  else
    return (.ok .pass, cache')

private def edgeReachableToRelease (edges : Array ConcreteEdge) (checkName : String) : Bool := Id.run do
  let mut adj : Std.HashMap String (Array String) := {}
  let mut starts : Array String := #[]
  for ce in edges do
    if ce.check == checkName && ce.status == .built then
      starts := starts.push ce.toNode
    for inp in ce.fromNodes do
      adj := adj.insert inp ((adj.getD inp #[]).push ce.toNode)
  if starts.isEmpty then return false
  let mut visited : Std.HashSet String := {}
  let mut stack := starts
  while h : stack.size > 0 do
    let cur := stack.back
    stack := stack.pop
    if cur == "release:v1" then return true
    if visited.contains cur then continue
    visited := visited.insert cur
    for nxt in adj.getD cur #[] do
      if !visited.contains nxt then stack := stack.push nxt
  return false

private inductive CtrlVerdict where
  | present
  | absent (reason : String)
  | unrunTimeout (step : String) (detail : String)

private def parseFileVerdict (ctrlId verdict : String) : CtrlVerdict :=
  if verdict.startsWith "PRESENT " then .present
  else if verdict.startsWith s!"UNRUN {ctrlId} unrun: timeout (timeout:" then
    let pre := s!"UNRUN {ctrlId} unrun: timeout (timeout:"
    let rest := String.ofList (verdict.toList.drop pre.length)
    let trimmed := if rest.endsWith ")" then String.ofList rest.toList.dropLast else rest
    match trimmed.splitOn ": " with
    | step :: dParts => .unrunTimeout step (String.intercalate ": " dParts)
    | [] => .unrunTimeout "step" trimmed
  else if verdict.startsWith s!"ABSENT {ctrlId} " then
    .absent (String.ofList (verdict.toList.drop (s!"ABSENT {ctrlId} ".length)))
  else
    .absent verdict

/-- One control's verdict in a controls proof (gofaster8 ctlreport): `PRESENT`, `ABSENT`, or `UNRUN` (a timeout), with
    the reason the proof printed for it, and the control's registry record. -/
structure ControlProof where
  spec : ControlSpec
  status : String
  reason : String := ""
  deriving Inhabited

/-- `v1 chain --controls`: prove every control of `CONTROLS.toml` PRESENT or name what is missing, with each control's
    verdict (`verifyControls` keeps only the lines). The release runs build their controls report from the verdicts
    (`controlsReportOf`); a bad input returns no verdict. -/
def verifyControlsProofs (tree? controlsOpt? linksOpt? workOpt? : Option System.FilePath := none)
    (requireFullContract : Bool := true)
    (timeoutMs? : Option Nat := none)
    (stepTimeouts : StepTimeouts := {}) :
    IO (Outcome × Array String × Array ControlProof) := do
  let ctrlPath ← match ← resolveControlsPath tree? controlsOpt? with
    | .ok p => pure p
    | .error e => return (.badInput, #[e], #[])
  let ctrls ← match ← parseControlsToml ctrlPath with
    | .ok cs => pure cs
    | .error e => return (.badInput, #[e], #[])

  if requireFullContract then
    let mut idSet : Std.HashSet String := {}
    for c in ctrls do idSet := idSet.insert c.id
    let mut missingIds : Array String := #[]
    for reqId in requiredControlIds do
      if !idSet.contains reqId then missingIds := missingIds.push reqId
    if !missingIds.isEmpty then
      return (.badInput, #[s!"{ctrlPath}: missing required control ID(s): {String.intercalate ", " missingIds.toList}"], #[])
    -- E1 (INTERFACE part 6): a production `--controls` run reads only the generated CONTROLS.toml, byte for byte.
    let genCtrl := V1.Controls.emitControlsToml V1.Controls.allControls
    match ← readUtf8File ctrlPath with
    | .ok txt =>
      if txt != genCtrl then
        return (.badInput, #[s!"{ctrlPath}: registry drift: text differs (`v1 control emit controls`)"], #[])
    | .error e => return (.badInput, #[s!"{ctrlPath}: {e}"], #[])

  -- R765.7 (carry-x23): the carry list names controls, once each, carried from v1 or all, with the ruling and a
  -- reason of record; anything else is the run's bad input, never a silent carry.
  let carryErrs := V1.Carry.lint (V1.Controls.rawControls.map fun c => (c.id, c.release))
  if !carryErrs.isEmpty then
    return (.badInput, carryErrs.map (s!"{ctrlPath}: " ++ ·), #[])

  let linksLookupTree := tree?.getD (System.FilePath.mk ".")
  let linksPath ← match linksOpt? with
    | some lp =>
      if ← isRegularFile lp then pure lp
      else return (.badInput, #[s!"missing chain map: {lp}"], #[])
    | none =>
      let sameDir := ctrlPath.parent.map (· / "LINKS.toml")
      match sameDir with
      | some sp =>
        if ← isRegularFile sp then pure sp
        else match ← resolveLinksPathWithFallback linksLookupTree with
          | .ok p => pure p
          | .error e => return (.badInput, #[e], #[])
      | none =>
        match ← resolveLinksPathWithFallback linksLookupTree with
        | .ok p => pure p
        | .error e => return (.badInput, #[e], #[])

  let linksSpecs ← match ← parseLinksToml linksPath with
    | .ok sp => pure sp
    | .error e => return (.badInput, #[e], #[])
  -- E1 (hole 1, INTERFACE part 6): a production `--controls` run reads only the generated map, byte for byte.
  if requireFullContract then
    let gen := V1.Controls.emitLinksToml V1.Controls.allControls (V1.Controls.notMovedEdges ++ V1.Controls.unownedEdges)
    match ← readUtf8File linksPath with
    | .ok txt =>
      if txt != gen then
        let why := (V1.Controls.mapDrift linksSpecs).getD "text differs (v1 control emit links)"
        return (.badInput, #[s!"{linksPath}: registry drift: {why}"], #[])
    | .error e => return (.badInput, #[s!"{linksPath}: {e}"], #[])

  let dummyUnit : BookIUnit := { num := 1, short := "I.1", json := .dict #[] }
  let (_, fullEdges) ← match expandGraph linksSpecs #[dummyUnit] {} requireFullContract false with
    | .ok g => pure g
    | .error e => return (.badInput, #[s!"{linksPath}: {e}"], #[])

  let mut builtChecks : Std.HashSet String := {}
  for sp in linksSpecs do
    if sp.status == .built then
      builtChecks := builtChecks.insert sp.check

  let workRoot ← match workOpt? with
    | some w => pure w
    | none =>
      let anchor := ctrlPath.parent.getD (System.FilePath.mk ".")
      let d ← defaultWorkDir anchor
      pure (d / "controls")

  let mut ctxCache : Std.HashMap String (Except String ChainCtx) := {}
  let mut lines : Array String := #[]
  let mut proofs : Array ControlProof := #[]
  let mut presentCount := 0
  let mut absentCount := 0
  let mut unrunTimeoutCount := 0
  let mut firstTimeoutStep? : Option String := none

  for ctrl in ctrls do
    let verdict : CtrlVerdict ← do
      if ctrl.routes.isEmpty then
        let extra := if ctrl.note.isEmpty then "no check function declared" else ctrl.note
        pure (.absent extra)
      else
        let mut curVerdict : CtrlVerdict := .present
        let regCtrl? := V1.Controls.allControls.find? (·.id == ctrl.id)
        for rt in ctrl.routes do
          match curVerdict with
          | .present => pure ()
          | _ => break
          if !checkRegistry.contains rt.check then
            curVerdict := .absent s!"check function '{rt.check}' not resolved in v1"
          else if !builtChecks.contains rt.check then
            curVerdict := .absent s!"edge '{rt.check}' is not status='built' in LINKS.toml"
          else if !edgeReachableToRelease fullEdges rt.check then
            curVerdict := .absent s!"edge '{rt.check}' is not connected to release:v1 in LINKS.toml"
          else if (!rt.expectKey.isEmpty && isPrereqControlFindingKey rt.expectKey) ||
                  (!rt.expectKeyPrefix.isEmpty && isPrereqControlFindingKey rt.expectKeyPrefix) then
            curVerdict := .absent s!"{ctrl.id} ({rt.check}) may not expect prerequisite finding key/prefix '{if !rt.expectKey.isEmpty then rt.expectKey else rt.expectKeyPrefix}'"
          else if rt.expectTarget.isEmpty || (trimStr rt.expectKey).isEmpty then
            curVerdict := .absent s!"{ctrl.id} ({rt.check}) missing required expect_target or exact expect_key"
          else if rt.cleanFixture.isEmpty || rt.plantFixture.isEmpty then
            curVerdict := .absent s!"{ctrl.id} ({rt.check}) missing clean_fixture or plant_fixture"
          else
            match ← resolveFixtureCandidates ctrlPath rt.cleanFixture,
                  ← resolveFixtureCandidates ctrlPath rt.plantFixture with
            | none, _ =>
              curVerdict := .absent s!"missing clean fixture directory: {rt.cleanFixture}"
            | _, none =>
              curVerdict := .absent s!"missing plant fixture directory: {rt.plantFixture}"
            | some cleanDir, some plantDir =>
              if (← pathsOverlapOrSame cleanDir workRoot) || (← pathsOverlapOrSame plantDir workRoot) then
                curVerdict := .absent s!"controls work directory overlaps fixture ({rt.cleanFixture} / {rt.plantFixture})"
              else
                let isFileRoute := rt.tier == "file" ||
                  (rt.tier.isEmpty && regCtrl?.any (fun rc => rc.tierOf rt.check == .file) == true)
                if isFileRoute then
                  match regCtrl? with
                  | none =>
                    curVerdict := .absent s!"tier-file control '{ctrl.id}' is not registered"
                  | some regC =>
                    let cleanReal ← try IO.FS.realPath cleanDir catch _ => pure cleanDir
                    let plantReal ← try IO.FS.realPath plantDir catch _ => pure plantDir
                    let rDecl : V1.Controls.RouteDecl := {
                      check := rt.check
                      clean := cleanReal.toString
                      plant := plantReal.toString
                      target := rt.expectTarget
                      key := rt.expectKey
                      keyPrefix := rt.expectKeyPrefix
                    }
                    -- I1 step 31: the one route's own compared declarations only. The copy kept every compared
                    -- declaration, so registryLint refused it for each other check's ("compared check ... needs a
                    -- tier-file route"): E18, X09 and, from step 28, E13 went ABSENT here, never under `control prove`.
                    -- (I1 step 37: a structure instance takes no field on a continuation line at a lower column than its
                    -- first field: step 31's two-line form did not parse, V1/Chain/Controls.lean:436:100)
                    let ownCompared := regC.compared.filter (·.check == rDecl.check)
                    let cOne : V1.Controls.Control := { regC with routes := #[rDecl], plants := #[], compared := ownCompared }
                    let (_, fVerdict) ← V1.Controls.proveFileControl cOne workRoot
                    curVerdict := parseFileVerdict ctrl.id fVerdict
                else
                  let (cleanRes, c1) ← evalRouteOnFixture ctxCache linksSpecs rt false cleanDir workRoot timeoutMs? stepTimeouts
                  ctxCache := c1
                  match cleanRes with
                  | .error e => curVerdict := .absent e
                  | .ok (.timeout step msg) =>
                    curVerdict := .unrunTimeout step s!"clean fixture {rt.check}: {msg}"
                  | .ok (.fail fs) =>
                    if let some tf := fs.find? (fun f => f.key.startsWith "timeout:") then
                      curVerdict := .unrunTimeout (timeoutStepFromCtrlKey tf.key) s!"clean fixture {rt.check}: {tf.msg}"
                    else
                      let msg := if h : 0 < fs.size then fs[0].msg else "clean fixture failed"
                      curVerdict := .absent s!"clean fixture failed {rt.check}: {msg}"
                  | .ok .missing => curVerdict := .absent s!"clean fixture missing {rt.check}"
                  | .ok .pass =>
                    let (plantRes, c2) ← evalRouteOnFixture ctxCache linksSpecs rt true plantDir workRoot timeoutMs? stepTimeouts
                    ctxCache := c2
                    match plantRes with
                    | .error e => curVerdict := .absent e
                    | .ok (.timeout step msg) =>
                      curVerdict := .unrunTimeout step s!"plant fixture {rt.check}: {msg}"
                    | .ok .pass => curVerdict := .absent s!"plant fixture stayed green for {rt.check} at {rt.expectTarget}"
                    | .ok .missing => curVerdict := .absent s!"plant fixture missing {rt.check}"
                    | .ok (.fail fs) =>
                      if let some tf := fs.find? (fun f => f.key.startsWith "timeout:") then
                        curVerdict := .unrunTimeout (timeoutStepFromCtrlKey tf.key) s!"plant fixture {rt.check}: {tf.msg}"
                      else if let some pf := fs.find? (fun f => isPrereqControlFindingKey f.key) then
                        curVerdict := .absent s!"plant fixture failed prerequisite ({pf.key}): {pf.msg}"
                      else if !fs.any (fun f => f.key == rt.expectKey) then
                        let gotKeys := String.intercalate ", " ((fs.map (·.key)).toList)
                        let prefNote :=
                          if !rt.expectKeyPrefix.isEmpty && fs.any (fun f => f.key.startsWith rt.expectKeyPrefix) then
                            s!" (diagnostic prefix '{rt.expectKeyPrefix}' matched, but exact key is required)"
                          else ""
                        curVerdict := .absent s!"plant fixture for {rt.check} did not emit exact key '{rt.expectKey}'{prefNote} (got: {gotKeys})"
        -- Prove every `[[control.plant]]` on its exact key (prerequisite guard is for routes only, never input-key plants).
        for (pl, pIdx) in ctrl.plants.toList.zipIdx do
          match curVerdict with
          | .present => pure ()
          | _ => break
          if !checkRegistry.contains pl.check then
            curVerdict := .absent s!"plant check function '{pl.check}' not resolved in v1"
          else if !builtChecks.contains pl.check then
            curVerdict := .absent s!"plant edge '{pl.check}' is not status='built' in LINKS.toml"
          else if !edgeReachableToRelease fullEdges pl.check then
            curVerdict := .absent s!"plant edge '{pl.check}' is not connected to release:v1 in LINKS.toml"
          else if pl.target.isEmpty || (trimStr pl.key).isEmpty || pl.fixture.isEmpty then
            curVerdict := .absent s!"{ctrl.id} ({pl.check}) plant missing fixture, expect_target or exact expect_key"
          else
            match ← resolveFixtureCandidates ctrlPath pl.fixture with
            | none =>
              curVerdict := .absent s!"missing plant fixture directory: {pl.fixture}"
            | some plantDir =>
              if ← pathsOverlapOrSame plantDir workRoot then
                curVerdict := .absent s!"controls work directory overlaps plant fixture ({pl.fixture})"
              else
                let isFilePlant := pl.tier == "file" ||
                  (pl.tier.isEmpty && regCtrl?.any (fun rc => rc.tierOf pl.check == .file) == true)
                if isFilePlant then
                  match regCtrl? with
                  | none =>
                    curVerdict := .absent s!"tier-file control '{ctrl.id}' is not registered"
                  | some regC =>
                    let plantReal ← try IO.FS.realPath plantDir catch _ => pure plantDir
                    let pDecl : V1.Controls.PlantDecl := {
                      check := pl.check, fixture := plantReal.toString, target := pl.target, key := pl.key
                    }
                    match ← V1.Controls.proveFilePlant regC pDecl workRoot (100 + pIdx + 1) with
                    | .ok _ => pure ()
                    | .bad d => curVerdict := .absent d
                    | .unrun step d => curVerdict := .unrunTimeout step d
                else
                  let pRt : ControlRoute := {
                    check := pl.check, cleanFixture := "", plantFixture := pl.fixture,
                    expectTarget := pl.target, expectKey := pl.key, tier := pl.tier
                  }
                  let (plantRes, cP) ← evalRouteOnFixture ctxCache linksSpecs pRt true plantDir workRoot timeoutMs? stepTimeouts
                  ctxCache := cP
                  match plantRes with
                  | .error e => curVerdict := .absent e
                  | .ok (.timeout step msg) =>
                    curVerdict := .unrunTimeout step s!"plant fixture {pl.check}: {msg}"
                  | .ok .pass => curVerdict := .absent s!"plant fixture stayed green for {pl.check} at {pl.target}"
                  | .ok .missing => curVerdict := .absent s!"plant fixture missing {pl.check}"
                  | .ok (.fail fs) =>
                    let isInputKey := V1.Controls.inputCauses.contains (V1.Controls.keyCause pl.key)
                    if let some tf := fs.find? (fun f => f.key.startsWith "timeout:") then
                      curVerdict := .unrunTimeout (timeoutStepFromCtrlKey tf.key) s!"plant fixture {pl.check}: {tf.msg}"
                    else if !isInputKey && fs.any (fun f => isPrereqControlFindingKey f.key) then
                      let pf := (fs.find? (fun f => isPrereqControlFindingKey f.key)).get!
                      curVerdict := .absent s!"plant fixture failed prerequisite ({pf.key}): {pf.msg}"
                    else if !fs.any (fun f => f.key == pl.key) then
                      let gotKeys := String.intercalate ", " ((fs.map (·.key)).toList)
                      curVerdict := .absent s!"plant fixture for {pl.check} did not emit exact key '{pl.key}' (got: {gotKeys})"
        pure curVerdict
    match verdict with
    | .present =>
      presentCount := presentCount + 1
      let routeLabel := String.intercalate " + " ((ctrl.routes.map (·.check)).toList)
      lines := lines.push s!"PRESENT {ctrl.id} ({routeLabel})"
      proofs := proofs.push { spec := ctrl, status := "PRESENT" }
    | .absent r =>
      absentCount := absentCount + 1
      lines := lines.push s!"ABSENT {ctrl.id} {r}"
      proofs := proofs.push { spec := ctrl, status := "ABSENT", reason := r }
    | .unrunTimeout step detail =>
      unrunTimeoutCount := unrunTimeoutCount + 1
      if firstTimeoutStep?.isNone then firstTimeoutStep? := some step
      lines := lines.push s!"UNRUN {ctrl.id} unrun: timeout (timeout:{step}: {detail})"
      proofs := proofs.push { spec := ctrl, status := "UNRUN", reason := s!"unrun: timeout (timeout:{step}: {detail})" }

  -- R765.7 (carry-x23): every carried control by name, after the verdicts (its own line above still says PRESENT,
  -- ABSENT or UNRUN: a carry spares the review only).
  match V1.Carry.carriedLines V1.Carry.entries (ctrls.map fun c => (c.id, c.release, c.carriedBy, c.carryReason)) with
  | .error errs => return (.badInput, errs.map (s!"{ctrlPath}: " ++ ·), #[])
  | .ok clines => lines := lines ++ clines
  if unrunTimeoutCount > 0 then
    lines := lines.push s!"controls: {ctrls.size} total, {presentCount} present, {absentCount} absent, {unrunTimeoutCount} unrun: timeout"
  else
    lines := lines.push s!"controls: {ctrls.size} total, {presentCount} present, {absentCount} absent"
  let outcome :=
    if absentCount > 0 then Outcome.fail
    else if unrunTimeoutCount > 0 then Outcome.timeout (firstTimeoutStep?.getD "step")
    else Outcome.pass
  return (outcome, lines, proofs)
where
  resolveLinksPathWithFallback (tree : System.FilePath) : IO (Except String System.FilePath) := do
    let mut cands := #[
      tree / "v1/chain/LINKS.toml",
      System.FilePath.mk "v1/chain/LINKS.toml",
      System.FilePath.mk "chain/LINKS.toml"
    ]
    let appLinks ← try
      let app ← IO.appPath
      match app.parent with
      | some p1 =>
        let p2? := p1.parent
        let p3? := p2?.bind (·.parent)
        let p4? := p3?.bind (·.parent)
        pure (([some p1, p2?, p3?, p4?].filterMap id).map (· / "chain/LINKS.toml"))
      | none => pure []
    catch _ => pure []
    for ap in appLinks do cands := cands.push ap
    for c in cands do
      if ← isRegularFile c then return .ok c
    return .error "missing chain map v1/chain/LINKS.toml (pass --links FILE)"

/-- `v1 chain --controls`: `verifyControlsProofs`, its outcome and lines. -/
def verifyControls (tree? controlsOpt? linksOpt? workOpt? : Option System.FilePath := none)
    (requireFullContract : Bool := true)
    (timeoutMs? : Option Nat := none)
    (stepTimeouts : StepTimeouts := {}) :
    IO (Outcome × Array String) := do
  let (o, lines, _) ← verifyControlsProofs tree? controlsOpt? linksOpt? workOpt? requireFullContract timeoutMs?
    stepTimeouts
  return (o, lines)

/-! ## The release runs' controls report (gofaster8 ctlreport; B-107 parts 3 and 7; N1's module request 4)

X10's `release_gate` judges a release with the controls report of this run (`ControlsReport`, X10 section 5): each
control's status, folds, checks and substantive keys, its source file with the SHA-256 of its current bytes and its
author, under the running checker's digests and registry pin. The report made here is the preflight one
(`callCoverageComplete = false`, no called checks): X10 finalizes it against this run's call log
(`finalizeCallCoverage`), refuses a control that is not `PRESENT` (`absent:<id>`), and refuses a report whose digests
are not the running checker's (`other_cut:controls`). -/

/-- The checker file that defines a control: `V1/Controls/<id without dashes>.lean`, as P05 finds it. -/
def controlSourceRel (id : String) : String := s!"V1/Controls/{id.replace "-" ""}.lean"

/-- The path a control's review row names in `evidence/process/p05/REVIEWED.tsv`: `v1/` and the checker file, the
    path P05 matches for the same file (`P05.load`: `"v1/" ++ p`), so one review row serves both. -/
def controlReviewPath (id : String) : String := "v1/" ++ controlSourceRel id

private def fileSha256OrEmpty (p : System.FilePath) : IO String := do
  if !(← isRegularFile p) then return ""
  try
    let bytes ← IO.FS.readBinFile p
    return Base.Sha256.digest bytes
  catch _ => return ""

private def uniqSorted (xs : Array String) : Array String := Id.run do
  let mut out : Array String := #[]
  for x in sortStrs xs do
    if out.back? != some x then out := out.push x
  return out

/-- One control's entry of the report, from its proof. `checks`: the checks its routes and plants prove (each must be
    called in this run: X10's `never_called`); `substantiveKeys`: their exact keys less the prerequisite (input) keys;
    `source`: `controlReviewPath`, with the SHA-256 of that file's bytes in the installed checker `root` (empty when the
    file is absent, so X10 refuses the control as `unreviewed`); `author`: the registry's (`ControlSpec.author`). -/
def controlRecordOf (root : System.FilePath) (p : ControlProof) : IO V1.Controls.X10.ControlRecordInfo := do
  let routeKeys := p.spec.routes.filterMap fun r =>
    let k := trimStr r.expectKey
    if k.isEmpty || V1.Controls.isPrerequisiteFindingKey k then none else some k
  let plantKeys := p.spec.plants.filterMap fun pl =>
    if V1.Controls.isPrerequisiteFindingKey pl.key then none else some pl.key
  let keys := uniqSorted (routeKeys ++ plantKeys)
  let checks := uniqSorted ((p.spec.routes.map (·.check)) ++ (p.spec.plants.map (·.check)))
  let srcSha ← fileSha256OrEmpty (root / controlSourceRel p.spec.id)
  return {
    id := p.spec.id, release := p.spec.release, status := p.status, folds := p.spec.folds, checks,
    substantiveKeys := keys, source := controlReviewPath p.spec.id, author := p.spec.author,
    sourceSha256 := srcSha, hasSubstantiveRoute := !p.spec.routes.isEmpty && !keys.isEmpty, reason := p.reason }

/-- The preflight controls report of a proof, under the running checker's digests (`v1Sha`, `linksSha`) and registry
    pin (`registrySha`), proved at `provedAt` (the run's `--at`). -/
def controlsReportOf (root : System.FilePath) (proofs : Array ControlProof)
    (v1Sha linksSha registrySha provedAt : String) : IO V1.Controls.X10.ControlsReport := do
  let mut entries : Array V1.Controls.X10.ControlRecordInfo := #[]
  for p in proofs do
    entries := entries.push (← controlRecordOf root p)
  return {
    v1Sha256 := v1Sha, linksSha256 := linksSha, registrySha256 := registrySha, provedAt := provedAt,
    entries := entries, callCoverageComplete := false, calledChecks := #[] }

/-- A release run's controls (`v1 chain --release`, `v1 tag` and `createTag`, all through `evaluateRelease`): the
    running checker's own registry, proved as a production `v1 chain --controls` proves it (the full contract, on the
    installed checker's `chain/CONTROLS.toml`, `chain/LINKS.toml` and fixtures, found through `IO.appPath` alone and
    never in the judged tree), in `work`, and the report of that proof. A drifted registry is the run's bad input
    (`.error`). When the installed checker, its digests or its registry pin cannot be read, the lines say why and no
    report is made: X10 then refuses on `report_absent:controls`, beside its own finding for the digests or the pin. -/
def proveReleaseControls (work : System.FilePath) (provedAt : String) :
    IO (Except String (Array String × Option V1.Controls.X10.ControlsReport)) := do
  let some root ← checkerInstallRoot?
    | return .ok (#["controls: no report: the installed checker (chain/LINKS.toml above the running binary) was not found"], none)
  let (o, lines, proofs) ← verifyControlsProofs none (some (root / "chain/CONTROLS.toml"))
    (some (root / "chain/LINKS.toml")) (some work) true
  if o == .badInput then
    return .error s!"controls: {String.intercalate "; " lines.toList}"
  match ← V1.Controls.X10.computeCheckerDigests, ← V1.Controls.X10.checkerRegistryPin with
  | .ok (v1Sha, linksSha), .ok pin =>
    let rep ← controlsReportOf root proofs v1Sha linksSha pin provedAt
    return .ok (lines, some rep)
  | .error f, _ => return .ok (lines.push s!"controls: no report: {f.msg}", none)
  | _, .error f => return .ok (lines.push s!"controls: no report: {f.msg}", none)

end V1.Chain
