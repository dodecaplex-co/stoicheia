import V1.Common
import V1.Reads

namespace V1.Chain

inductive EdgeStatus where
  | built
  | missing
  deriving Repr, BEq, DecidableEq, Inhabited

structure EdgeSpec where
  id : String
  fromPats : Array String
  toPat : String
  check : String
  status : EdgeStatus
  note : String := ""
  deriving Repr, Inhabited

structure ConcreteEdge where
  key : String
  id : String
  fromNodes : Array String
  toNode : String
  check : String
  status : EdgeStatus
  unit? : Option BookIUnit := none
  label : String
  deriving Inhabited

structure Finding where
  key : String
  msg : String
  deriving Repr, BEq, Inhabited

structure Postulate1Call where
  line : Nat
  bothGiven : Bool
  pt1 : String := ""
  pt2 : String := ""
  deriving Repr, BEq, Inhabited

structure ConstRef where
  line : Nat
  name : String
  deriving Repr, BEq, Inhabited

structure FVarBinder where
  fid : String
  userName : String
  line : Nat
  col : Nat
  deriving Repr, BEq, Inhabited

structure FVarUse where
  fid : String
  line : Nat
  col : Nat
  deriving Repr, BEq, Inhabited

structure PropElabInfo where
  ok : Bool := false
  constRefs : Array ConstRef := #[]
  fvarBinders : Array FVarBinder := #[]
  fvarUses : Array FVarUse := #[]
  postulate1Calls : Array Postulate1Call := #[]
  deriving Inhabited

def isCoreFoundationModule (_propNums : Array Nat) (mod : String) : Bool :=
  !mod.startsWith "Elements.BookI." && mod != "Elements.BookI" &&
  !(mod == "Audit" || mod.startsWith "Audit.") && mod != "Elements" && mod != "Elements.Companions" &&
  !(mod.startsWith "Elements.BookII") && !(mod.startsWith "Elements.BookIII")

inductive EdgeResult where
  | pass
  | fail (findings : Array Finding)
  | missing
  | timeout (step : String) (msg : String)
  deriving Repr, BEq, Inhabited

structure NodeStatus where
  node : String
  isGreen : Bool
  isTimeout : Bool := false
  timeoutStep? : Option String := none
  cause? : Option String := none
  causeDist : Nat := 0
  causeIsMissing : Bool := false
  directFails : Array (ConcreteEdge × Array Finding) := #[]
  deriving Inhabited

structure ChainReport where
  nodes : Array NodeStatus
  edges : Array ConcreteEdge
  missingEdgeCount : Nat
  edgeResults : Std.HashMap String EdgeResult
  releaseGreen : Bool
  hasTimeout : Bool := false
  firstTimeoutStep? : Option String := none
  redNodeCount : Nat := 0
  timeoutNodeCount : Nat := 0
  deriving Inhabited

structure RootFinding where
  root : String
  cause : String
  reaches : Array String := #[]
  deriving Repr, BEq, Inhabited

structure CascadeReport where
  touched : Array (String × Array String)
  turnedRed : Array (String × String)
  turnedGreen : Array String
  newFindings : Array (String × String) := #[]
  rootFindings : Array RootFinding := #[]
  removedNodes : Array String := #[]
  addedNodes : Array String := #[]
  deriving Inhabited

def EdgeResult.isOk : EdgeResult → Bool
  | .pass => true
  | _ => false

def EdgeResult.isTimeout : EdgeResult → Bool
  | .timeout _ _ => true
  | _ => false

def EdgeResult.timeoutStep? : EdgeResult → Option String
  | .timeout s _ => some s
  | .fail fs => do
    let f ← fs.find? (fun f => f.key.startsWith "timeout:")
    let step := ((String.ofList (f.key.toList.drop 8)).splitOn ":").headD "step"
    some step
  | _ => none

def EdgeResult.firstMsg : EdgeResult → String
  | .pass => "ok"
  | .missing => "missing edge check"
  | .timeout s m => s!"unchecked: timeout (timeout:{s}: {m})"
  | .fail fs =>
    match fs.find? (fun f => !f.key.startsWith "timeout:") with
    | some f => f.msg
    | none => if h : 0 < fs.size then fs[0].msg else "check failed"

def chainLinksSchema : String := "stoicheia.chain-links/1"

def requiredGlobalNodes : Array String := #[
  "foundations", "overlaps", "companions", "facts", "certificate", "graph",
  -- bz begin
  "axioms-doc", "index", "book:I", "release:v1", "bookzero", "bookzero-audit"
  -- bz end
]

def requiredUnitNodeKinds : Array String := #[
  "heath", "text", "statement", "proof", "facts",
  "record", "figures", "page", "commentary"
]

structure RequiredEdgeContract where
  id : String
  reqFromPats : Array String
  toPat : String
  check : String
  isDeferred : Bool := false
  deriving Repr, BEq, Inhabited

/- E1 (hole 1): the required edge contracts are no longer a hand list here. They are derived from every edge the
   control files, the not-yet-moved checks and `unownedEdges` declare (`V1.Chain.requiredEdgeContracts`, in
   `V1/Controls/Registry.lean`), and passed to `expandGraphWith`; `V1.Chain.expandGraph` there keeps the old
   signature. Types cannot import the control list. -/

def parseLinksToml (p : System.FilePath) : IO (Except String (Array EdgeSpec)) := do
  if !(← isRegularFile p) then
    return .error s!"missing chain map: {p}"
  let txt ← match ← readUtf8File p with
    | .ok s => pure s
    | .error e => return .error e
  let doc ← match parseTomlStr txt with
    | .ok v => pure v
    | .error e => return .error s!"{p}: {e}"
  let some schemaStr := valFieldStr? doc "schema"
    | return .error s!"{p}: missing required schema = \"{chainLinksSchema}\""
  if schemaStr != chainLinksSchema then
    return .error s!"{p}: unsupported schema '{schemaStr}' (expected '{chainLinksSchema}')"
  let some edgeArr := valField? doc "edge" >>= valList?
    | return .error s!"{p}: missing [[edge]] array"
  if edgeArr.isEmpty then
    return .error s!"{p}: [[edge]] array must not be empty"
  let mut specs : Array EdgeSpec := #[]
  let mut seenIds : Std.HashSet String := {}
  for idx in [:edgeArr.size] do
    let ev := edgeArr[idx]!
    let some toPat := valFieldStr? ev "to"
      | return .error s!"{p}: edge[{idx}] missing string 'to'"
    if (trimStr toPat).isEmpty then
      return .error s!"{p}: edge[{idx}] has empty 'to'"
    let some check := valFieldStr? ev "check"
      | return .error s!"{p}: edge[{idx}] missing string 'check'"
    if (trimStr check).isEmpty then
      return .error s!"{p}: edge[{idx}] has empty 'check'"
    let some statusStr := valFieldStr? ev "status"
      | return .error s!"{p}: edge[{idx}] missing string 'status'"
    let status ← match statusStr with
      | "built" => pure EdgeStatus.built
      | "missing" => pure EdgeStatus.missing
      | _ => return .error s!"{p}: edge[{idx}] invalid status '{statusStr}' (expected 'built' or 'missing')"
    let fromPats ← match valField? ev "from" with
      | none => pure #[]
      | some (.str s) => pure #[Base.text s]
      | some (.list xs) =>
        let mut arr : Array String := #[]
        for x in xs do
          let some s := valStr? x
            | return .error s!"{p}: edge[{idx}] 'from' element is not a string"
          arr := arr.push s
        pure arr
      | some _ => return .error s!"{p}: edge[{idx}] 'from' must be a string or list of strings"
    let id := (valFieldStr? ev "id").getD s!"{check}@{toPat}"
    if seenIds.contains id then
      return .error s!"{p}: duplicate edge id '{id}'"
    seenIds := seenIds.insert id
    let note := (valFieldStr? ev "note").getD ""
    specs := specs.push { id, fromPats, toPat, check, status, note }
  return .ok specs

/-- E1 (hole 8): a node pattern is split on `:`; every segment that is exactly `u` is the unit placeholder. A pattern
    with one is unit-scoped (`commentary:u`, `readfolder:u`, `read:u:claude`). The one parser of node templates:
    `expandGraph`, `v1 control run` and the harness's target check all use it. -/
def nodeTemplateHasUnit (pat : String) : Bool :=
  (pat.splitOn ":").any (· == "u")

/-- E1 (hole 8): substitute the unit for every `u` segment (`read:u:claude` → `read:I.1:claude`). -/
def substUnitTemplate (pat : String) (u : BookIUnit) : String :=
  if nodeTemplateHasUnit pat then
    String.intercalate ":" ((pat.splitOn ":").map fun s => if s == "u" then u.short else s)
  else pat

private def hasUnitSuffix (pat : String) : Bool :=
  nodeTemplateHasUnit pat

private def substUnit (pat : String) (u : BookIUnit) : String :=
  substUnitTemplate pat u

/-- Sort place of a node's kind (its first segment). E1 adds the kinds of INTERFACE part 9 without moving any old
    kind relative to another: unit kinds `readfolder`, `read`, `clear` after `commentary`; the global input kinds
    after `index`. -/
private def unitKindOrder (node : String) : Nat :=
  let kind := (node.splitOn ":").headD node
  match kind with
  | "heath" => 0
  | "foundations" => 1
  -- bz begin
  | "bookzero" => 1
  | "bookzero-audit" => 28
  -- bz end
  | "text" => 2
  | "statement" => 3
  | "overlaps" => 4
  | "companions" => 5
  | "axioms-doc" => 6
  | "proof" => 7
  | "facts" => 8
  | "figures" => 9
  | "commentary" => 10
  | "readfolder" => 11
  | "read" => 12
  | "clear" => 13
  | "record" => 14
  | "page" => 15
  | "certificate" => 16
  | "graph" => 17
  | "index" => 18
  | "policy" => 19
  | "checker" => 20
  | "evidence" => 21
  | "release-inputs" => 22
  | "cut" => 23
  | "public-before" => 24
  | "cutover" => 25
  | "process" => 26
  | "process-ok" => 26
  | "rubric" => 27
  | "wholebook" => 28
  | "findings" => 29
  | "evaluation" => 29
  | "lint" => 30
  | "public-docs" => 31
  | "book" => 32
  | "release" => 33
  | _ => 34

def nodeSortLT (a b : String) : Bool :=
  let ka := unitKindOrder a
  let kb := unitKindOrder b
  if ka != kb then ka < kb else a < b

/-- E1 (hole 1): `expandGraph` with the required edge contracts passed in (derived from the control records). -/
def expandGraphWith (contracts : Array RequiredEdgeContract) (specs : Array EdgeSpec) (units : Array BookIUnit)
    (extraEdgeDeps : Std.HashMap String (Array String) := {})
    (validateContract : Bool := true)
    (allowDeferredPlaceholders : Bool := false) :
    Except String (Array String × Array ConcreteEdge) := do
  if specs.isEmpty then
    throw "chain graph has no edge specs"
  if units.isEmpty then
    throw "chain graph has no Book I proposition units"
  let mut edges : Array ConcreteEdge := #[]
  let mut seenKeys : Std.HashSet String := {}
  let mut nodeSet : Std.HashSet String := {}

  let addEdge := fun (arr : Array ConcreteEdge) (seen : Std.HashSet String)
      (nset : Std.HashSet String) (id : String) (froms0 : Array String) (toN : String)
      (check : String) (status : EdgeStatus) (unit? : Option BookIUnit) (rawLabel : String) => do
    let baseKey := s!"{id}@{toN}"
    if seen.contains baseKey then
      throw s!"duplicate concrete edge '{baseKey}'"
    let mut froms : Array String := #[]
    for f in froms0 do
      if !froms.contains f then froms := froms.push f
    for extra in extraEdgeDeps.getD baseKey #[] do
      if !froms.contains extra then froms := froms.push extra
    let label := if froms.isEmpty then toN
      else if froms.size <= 6 then s!"{String.intercalate ", " froms.toList} -> {toN}"
      else rawLabel
    let mut ns := nset.insert toN
    for f in froms do ns := ns.insert f
    let e : ConcreteEdge := { key := baseKey, id, fromNodes := froms, toNode := toN, check, status, unit?, label }
    return (arr.push e, seen.insert baseKey, ns)

  for sp in specs do
    if hasUnitSuffix sp.toPat then
      for u in units do
        let toN := substUnit sp.toPat u
        let froms := sp.fromPats.map (substUnit · u)
        let rawLabel := if froms.isEmpty then toN
          else s!"{String.intercalate ", " froms.toList} -> {toN}"
        let (edges', seen', nset') ← addEdge edges seenKeys nodeSet sp.id froms toN sp.check sp.status (some u) rawLabel
        edges := edges'; seenKeys := seen'; nodeSet := nset'
    else
      let toN := sp.toPat
      let mut froms : Array String := #[]
      for fp in sp.fromPats do
        if hasUnitSuffix fp then
          for u in units do
            froms := froms.push (substUnit fp u)
        else
          froms := froms.push fp
      let rawLabel := if froms.isEmpty then toN
        else s!"{String.intercalate ", " sp.fromPats.toList} -> {toN}"
      let (edges', seen', nset') ← addEdge edges seenKeys nodeSet sp.id froms toN sp.check sp.status none rawLabel
      edges := edges'; seenKeys := seen'; nodeSet := nset'

  let allNodes := nodeSet.toArray.qsort nodeSortLT
  if allNodes.isEmpty || edges.isEmpty then
    throw "chain graph expanded to empty node or edge set"

  for sp in specs do
    if sp.id != "release_gate" && (sp.check == "release_gate" || sp.check == "test_placeholder") then
      if !(allowDeferredPlaceholders && contracts.any (fun c => c.id == sp.id && c.isDeferred)) then
        throw s!"chain map edge '{sp.id}' cannot use pass-through check '{sp.check}'"

  if validateContract then
    if !nodeSet.contains "release:v1" then
      throw "chain graph missing required release root 'release:v1'"
    for gn in requiredGlobalNodes do
      -- bz begin
      -- Fixture maps select their own control contracts. The audit's nodes become
      -- mandatory with its contract, as its built edge does in production.
      if (gn == "bookzero" || gn == "bookzero-audit") &&
          !contracts.any (fun c => c.id == "bookzero_read") then continue
      -- bz end
      if !nodeSet.contains gn then
        throw s!"chain graph missing required global node '{gn}'"
    for u in units do
      for k in requiredUnitNodeKinds do
        let un := s!"{k}:{u.short}"
        if !nodeSet.contains un then
          throw s!"chain graph missing required unit node '{un}'"
    let mut specById : Std.HashMap String EdgeSpec := {}
    for sp in specs do specById := specById.insert sp.id sp
    for req in contracts do
      let some sp := specById[req.id]?
        | throw s!"chain map missing required edge '{req.id}'"
      if sp.toPat != req.toPat then
        throw s!"chain map edge '{req.id}' has target '{sp.toPat}', expected '{req.toPat}'"
      for rf in req.reqFromPats do
        if !sp.fromPats.contains rf then
          throw s!"chain map edge '{req.id}' missing required upstream '{rf}'"
      if req.isDeferred && allowDeferredPlaceholders then
        if sp.check != req.check && sp.check != "release_gate" && sp.check != "test_placeholder" then
          throw s!"chain map deferred edge '{req.id}' has check '{sp.check}', expected '{req.check}' or test placeholder"
      else
        if sp.check != req.check then
          throw s!"chain map edge '{req.id}' has check '{sp.check}', expected '{req.check}'"

  let mut indeg : Std.HashMap String Nat := {}
  let mut children : Std.HashMap String (Array String) := {}
  let mut parents : Std.HashMap String (Array String) := {}
  for n in allNodes do
    indeg := indeg.insert n 0
  for e in edges do
    for f in e.fromNodes do
      if f == e.toNode then
        throw s!"self-loop in chain graph at {f}"
      let cs := children.getD f #[]
      if !cs.contains e.toNode then
        children := children.insert f (cs.push e.toNode)
        indeg := indeg.insert e.toNode (indeg.getD e.toNode 0 + 1)
      let ps := parents.getD e.toNode #[]
      if !ps.contains f then
        parents := parents.insert e.toNode (ps.push f)

  let mut ready : Array String := #[]
  for n in allNodes do
    if indeg.getD n 0 == 0 then
      ready := ready.push n
  let mut topo : Array String := #[]
  while !ready.isEmpty do
    ready := ready.qsort (fun a b => !nodeSortLT a b)
    let cur := ready.back!
    ready := ready.pop
    topo := topo.push cur
    for nxt in children.getD cur #[] do
      let d := indeg.getD nxt 1 - 1
      indeg := indeg.insert nxt d
      if d == 0 then
        ready := ready.push nxt
  if topo.size != allNodes.size then
    throw "cycle detected in chain graph"

  if validateContract then
    let mut reach : Std.HashSet String := {}
    let mut q : Array String := #["release:v1"]
    while !q.isEmpty do
      let cur := q.back!
      q := q.pop
      if reach.contains cur then continue
      reach := reach.insert cur
      for p in parents.getD cur #[] do
        if !reach.contains p then q := q.push p
    for n in allNodes do
      if !reach.contains n then
        throw s!"disconnected node in chain graph (cannot reach release:v1): '{n}'"

  return (topo, edges)

private def isBetterCause (candDist : Nat) (candMiss : Bool) (cur? : Option (Nat × Bool × String)) : Bool :=
  match cur? with
  | none => true
  | some (curDist, curMiss, _) =>
    if candDist != curDist then candDist < curDist
    else !candMiss && curMiss

def evaluateGraph (topoNodes : Array String) (edges : Array ConcreteEdge)
    (results : Std.HashMap String EdgeResult) : ChainReport := Id.run do
  let mut inEdges : Std.HashMap String (Array ConcreteEdge) := {}
  for e in edges do
    inEdges := inEdges.insert e.toNode ((inEdges.getD e.toNode #[]).push e)

  let mut statusMap : Std.HashMap String NodeStatus := {}
  let mut outNodes : Array NodeStatus := #[]
  let mut anyEdgeTimeoutStep? : Option String := none
  for n in topoNodes do
    let inc := inEdges.getD n #[]
    let mut directFails : Array (ConcreteEdge × Array Finding) := #[]
    let mut bestRed? : Option (Nat × Bool × String) := none
    let mut bestTimeout? : Option (Nat × String × String) := none
    for e in inc do
      let res := results.getD e.key (if e.status == .missing then .missing else .fail #[{ key := "missing_result", msg := "edge not evaluated" }])
      match res with
      | .pass => pure ()
      | .missing =>
        directFails := directFails.push (e, #[{ key := "missing", msg := "missing edge check" }])
        let msg := s!"{e.label} {e.check}: missing edge check"
        if isBetterCause 0 true bestRed? then
          bestRed? := some (0, true, msg)
      | .fail fs =>
        -- A red edge may also contain unfinished work. Keep red precedence while
        -- preserving the timeout for summaries, controls and cascade suppression.
        if let some step := res.timeoutStep? then
          if anyEdgeTimeoutStep?.isNone then anyEdgeTimeoutStep? := some step
          let msg := (fs.find? (fun f => f.key.startsWith "timeout:")).map (·.msg) |>.getD "timeout"
          if bestTimeout?.isNone then
            bestTimeout? := some (0, step, s!"{e.label} {e.check} [timeout:{step}]: {msg}")
        let nonTo := fs.filter (fun f => !f.key.startsWith "timeout:")
        if !nonTo.isEmpty || fs.isEmpty then
          let fs' := if nonTo.isEmpty then #[{ key := "fail", msg := "failed" }] else nonTo
          directFails := directFails.push (e, fs')
          let msg := s!"{e.label} {e.check}: {fs'[0]!.msg}"
          if isBetterCause 0 false bestRed? then
            bestRed? := some (0, false, msg)
      | .timeout step msg =>
        if anyEdgeTimeoutStep?.isNone then
          anyEdgeTimeoutStep? := some step
        let tMsg := s!"{e.label} {e.check} [timeout:{step}]: unchecked: timeout ({msg})"
        if bestTimeout?.isNone then
          bestTimeout? := some (0, step, tMsg)
    if bestRed?.isNone then
      for e in inc do
        for p in e.fromNodes do
          if let some ps := statusMap[p]? then
            if !ps.isGreen && !ps.isTimeout then
              let cMsg := ps.cause?.getD "upstream failed"
              if isBetterCause (ps.causeDist + 1) ps.causeIsMissing bestRed? then
                bestRed? := some (ps.causeDist + 1, ps.causeIsMissing, cMsg)
            else if ps.isTimeout then
              let stp := ps.timeoutStep?.getD "step"
              let cMsg := ps.cause?.getD s!"unchecked: timeout (timeout:{stp})"
              match bestTimeout? with
              | none => bestTimeout? := some (ps.causeDist + 1, stp, cMsg)
              | some (curD, _, _) =>
                if ps.causeDist + 1 < curD then
                  bestTimeout? := some (ps.causeDist + 1, stp, cMsg)
    let st : NodeStatus := match bestRed?, bestTimeout? with
      | some (d, m, c), _ =>
        { node := n, isGreen := false, isTimeout := false, cause? := some c, causeDist := d, causeIsMissing := m, directFails }
      | none, some (d, step, c) =>
        { node := n, isGreen := false, isTimeout := true, timeoutStep? := some step, cause? := some c, causeDist := d, causeIsMissing := false, directFails }
      | none, none =>
        { node := n, isGreen := true, isTimeout := false }
    statusMap := statusMap.insert n st
    outNodes := outNodes.push st

  let missingEdgeCount := (edges.filter (·.status == .missing)).size
  let redNodeCount := (outNodes.filter fun ns => !ns.isGreen && !ns.isTimeout).size
  let timeoutNodeCount := (outNodes.filter (·.isTimeout)).size
  let hasTimeout := anyEdgeTimeoutStep?.isSome || timeoutNodeCount > 0
  let firstTimeoutStep? := anyEdgeTimeoutStep?.orElse fun _ =>
    (outNodes.find? (·.isTimeout)).bind (·.timeoutStep?)
  let releaseGreen :=
    !outNodes.isEmpty && !edges.isEmpty && !hasTimeout &&
    match statusMap["release:v1"]? with
    | some st => st.isGreen && outNodes.all (·.isGreen)
    | none => false
  return {
    nodes := outNodes, edges, missingEdgeCount, edgeResults := results,
    releaseGreen, hasTimeout, firstTimeoutStep?, redNodeCount, timeoutNodeCount
  }

private def regressedCauses (baseRes treeRes : EdgeResult) : Array Finding :=
  match baseRes, treeRes with
  | _, .pass => #[]
  | _, .timeout _ _ => #[]
  | .missing, .missing => #[]
  | .pass, .missing => #[{ key := "missing", msg := "missing edge check" }]
  | .fail _, .missing => #[{ key := "missing", msg := "missing edge check" }]
  | .timeout _ _, .missing => #[{ key := "missing", msg := "missing edge check" }]
  | .pass, .fail fs => if fs.isEmpty then #[{ key := "fail", msg := "check failed" }] else fs
  | .missing, .fail fs => if fs.isEmpty then #[{ key := "fail", msg := "check failed" }] else fs
  | .timeout _ _, .fail fs => if fs.isEmpty then #[{ key := "fail", msg := "check failed" }] else fs
  | .fail bfs, .fail tfs => Id.run do
    let mut baseCounts : Std.HashMap String Nat := {}
    for bf in bfs do
      baseCounts := baseCounts.insert bf.key (baseCounts.getD bf.key 0 + 1)
    let mut seenCounts : Std.HashMap String Nat := {}
    let mut out : Array Finding := #[]
    for tf in tfs do
      let c := seenCounts.getD tf.key 0 + 1
      seenCounts := seenCounts.insert tf.key c
      if c > baseCounts.getD tf.key 0 then
        out := out.push tf
    return out

private def edgeAllFindings (res : EdgeResult) : Array Finding :=
  match res with
  | .pass => #[]
  | .timeout _ _ => #[]
  | .missing => #[{ key := "missing", msg := "missing edge check" }]
  | .fail fs => if fs.isEmpty then #[{ key := "fail", msg := "check failed" }] else fs

def computeCascade (baseRep headRep : ChainReport)
    (touched : Array (String × Array String)) : CascadeReport := Id.run do
  let mut inEdges : Std.HashMap String (Array ConcreteEdge) := {}
  let mut children : Std.HashMap String (Array String) := {}
  for e in headRep.edges do
    inEdges := inEdges.insert e.toNode ((inEdges.getD e.toNode #[]).push e)
    for f in e.fromNodes do
      let cs := children.getD f #[]
      if !cs.contains e.toNode then
        children := children.insert f (cs.push e.toNode)

  let reachableDownstream := fun (start : String) => Id.run do
    let mut visited : Std.HashSet String := {}
    let mut stack : Array String := children.getD start #[]
    let mut out : Array String := #[]
    while h : stack.size > 0 do
      let cur := stack.back
      stack := stack.pop
      if cur == start || visited.contains cur then continue
      visited := visited.insert cur
      out := out.push cur
      for nxt in children.getD cur #[] do
        if !visited.contains nxt then
          stack := stack.push nxt
    return out.qsort nodeSortLT

  let mut baseMap : Std.HashMap String NodeStatus := {}
  for ns in baseRep.nodes do baseMap := baseMap.insert ns.node ns
  let mut headMap : Std.HashMap String NodeStatus := {}
  for ns in headRep.nodes do headMap := headMap.insert ns.node ns

  let mut regressed : Std.HashMap String (Nat × Array String) := {}
  let mut rootFindings : Array RootFinding := #[]
  let mut newFindings : Array (String × String) := #[]
  for ns in headRep.nodes do
    let n := ns.node
    let inc := inEdges.getD n #[]
    let mut directCauses : Array String := #[]
    for e in inc do
      let tr := headRep.edgeResults.getD e.key (if e.status == .missing then .missing else .fail #[{ key := "missing_result", msg := "edge not evaluated" }])
      let newFs := match baseRep.edgeResults[e.key]? with
        | some br => regressedCauses br tr
        | none => edgeAllFindings tr
      for f in newFs do
        directCauses := directCauses.push s!"{e.label} {e.check} [{f.key}]: {f.msg}"
    if !directCauses.isEmpty then
      regressed := regressed.insert n (0, directCauses)
      let reaches := reachableDownstream n
      for c in directCauses do
        rootFindings := rootFindings.push { root := n, cause := c, reaches }
        let formatted := if reaches.isEmpty then c
          else s!"{c} (reaches: {String.intercalate ", " reaches.toList})"
        newFindings := newFindings.push (n, formatted)
    else
      let mut minDist? : Option Nat := none
      let mut upCauses : Array String := #[]
      for e in inc do
        for p in e.fromNodes do
          if let some (d, cs) := regressed[p]? then
            match minDist? with
            | none =>
              minDist? := some (d + 1)
              upCauses := cs
            | some md =>
              if d + 1 < md then
                minDist? := some (d + 1)
                upCauses := cs
              else if d + 1 == md then
                for c in cs do
                  if !upCauses.contains c then
                    upCauses := upCauses.push c
      if let some md := minDist? then
        if !upCauses.isEmpty then
          regressed := regressed.insert n (md, upCauses)

  let mut unionNodes : Array String := #[]
  let mut seen : Std.HashSet String := {}
  for ns in headRep.nodes do
    if !seen.contains ns.node then
      seen := seen.insert ns.node
      unionNodes := unionNodes.push ns.node
  let mut baseOnly : Array String := #[]
  for ns in baseRep.nodes do
    if !seen.contains ns.node then
      seen := seen.insert ns.node
      baseOnly := baseOnly.push ns.node
  unionNodes := unionNodes ++ (baseOnly.qsort nodeSortLT)

  let mut turnedRed : Array (String × String) := #[]
  let mut turnedGreen : Array String := #[]
  let mut removedNodes : Array String := #[]
  let mut addedNodes : Array String := #[]

  for n in unionNodes do
    match baseMap[n]?, headMap[n]? with
    | some bs, some hs =>
      if bs.isGreen && !hs.isGreen && !hs.isTimeout then
        let cs := (regressed[n]?.map (·.2)).getD #[hs.cause?.getD "failed"]
        turnedRed := turnedRed.push (n, cs.getD 0 (hs.cause?.getD "failed"))
      else if !bs.isGreen && !bs.isTimeout && hs.isGreen then
        turnedGreen := turnedGreen.push n
    | some _, none =>
      removedNodes := removedNodes.push n
    | none, some _ =>
      addedNodes := addedNodes.push n
    | none, none => pure ()

  return { touched, turnedRed, turnedGreen, newFindings, rootFindings, removedNodes, addedNodes }

end V1.Chain
