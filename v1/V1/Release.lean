import V1.Chain
import V1.Release.Conditions

/-!
# Release preparation

R771.7 puts the release's 88 conditions in Lean. R664.8 orders one private run,
its non-authorizing receipt, its immutable decision, then the owner's word.
The production command composes the same public functions as `chainTreeImpl`,
retaining the invocation log for the decision. Only `--out` writes the two
preparation files; `--dry-run` judges the same conditions without writing them.
-/

namespace V1.Release

open V1 V1.Chain V1.Controls

def receiptPath : String := "evidence/release/PRIVATE-RUN.toml"

/-- The bytes prepared from one run and the three digests the owner's word binds (R664.8, R664.11). -/
structure Prepared where
  receipt : String
  decision : String
  treeSha256 : String
  controlsSha256 : String
  decisionSha256 : String
  deriving Repr, BEq, Inhabited

private def shaText (s : String) : String := Base.Sha256.digest s.toUTF8

private def uniqueSorted (xs : Array String) : Array String := Id.run do
  let mut out := #[]
  for x in xs.qsort (· < ·) do
    if out.back? != some x then out := out.push x
  return out

/-- Pure preparation from one evaluation's facts, digests, time and packet inventory (R664.8).
    Refuse red private prerequisites, incomplete call coverage, or an inventory that feeds the receipt
    into itself. The decision adds the receipt at its eventual packet path, then uses X10's canonical
    projections; neither receipt nor decision authorizes a release. No files are read or written here. -/
def prepareTexts (facts : X10.ReleaseFacts) (treeSha manifestSha atS : String)
    (inventory : Array (String × String)) : Except (Array String) Prepared := do
  let some nodes := facts.nodes? | throw #["no chain report: no node outcomes"]
  let some edges := facts.edges? | throw #["no chain report: no edge outcomes"]
  if !(#["book:I", "wholebook:I"].all (fun id => nodes.any (·.node == id))) then
    throw #["report_absent:chain: book:I and wholebook:I must both have outcomes"]
  let some rep := facts.controlsReport? | throw #["no controls report"]
  let some log := facts.callLog? | throw #["no call log of this run"]
  let some v1Sha := facts.v1Digest? | throw #["no running checker digest"]
  let some linksSha := facts.linksDigest? | throw #["no running links digest"]
  if rep.v1Sha256 != v1Sha || rep.linksSha256 != linksSha then throw #["other_cut:controls"]
  if rep.provedAt != atS || (parseRfc3339 atS).isNone then
    throw #["controls_proved_at and decided_at must be this run's --at"]
  if !(#[treeSha, manifestSha, v1Sha, linksSha].all isHexLower64) then throw #["invalid run digest"]
  let (finalRep, callFs) ← match X10.finalizeCallCoverage rep (some log) with
    | .ok p => pure p
    | .error f => throw #[s!"{f.key}: {f.msg}"]
  let mut why := callFs.map (fun f => s!"{f.key}: {f.msg}")
  for n in nodes do
    if n.node != "release:v1" && !n.isGreen then why := why.push s!"RED node {n.node}: {n.cause}"
  for c in rep.entries do
    if X10.releaseRuns c.release && c.status != "PRESENT" then
      why := why.push s!"absent:{c.id}: {c.status}"
  for e in edges do
    if e.status == "missing" then why := why.push s!"missing_edge:{e.id}"
  let priv := edges.filter (fun e => e.toNode != "release:v1" && e.id != "release_gate")
  for e in priv do
    if e.status != "pass" && !V1.Release.deferralExempts facts.deferredEdgeIds e.id e.check e.toNode e.status then
      why := why.push s!"RED edge {e.id} -> {e.toNode}: {e.status}"
  for (p, h) in inventory do
    if X10.authorizationExcludedPaths.contains p then why := why.push s!"authorization input {p}"
    if !isHexLower64 h then why := why.push s!"invalid input digest {p}"
  let sorted := inventory.qsort (fun a b => a.1 < b.1)
  for i in [1:sorted.size] do
    if sorted[i-1]!.1 == sorted[i]!.1 then why := why.push s!"duplicate input {sorted[i]!.1}"
  if !why.isEmpty then throw why
  let receipt ← match X10.producePrivateRunToml v1Sha linksSha treeSha manifestSha sorted priv
      (uniqueSorted (priv.map (·.id))) facts.deferredEdgeIds with
    | .ok s => pure s
    | .error f => throw #[s!"{f.key}: {f.msg}"]
  let inv := (sorted.push (receiptPath, shaText receipt)).qsort (fun a b => a.1 < b.1)
  let controlsSha := X10.canonicalControlsSha256 finalRep
  let chainSha := X10.canonicalChainSha256 nodes edges inv
  let decision := X10.prepareDecisionToml v1Sha treeSha controlsSha atS chainSha atS inv
  return {
    receipt, decision, treeSha256 := treeSha, controlsSha256 := controlsSha
    decisionSha256 := shaText decision }

/-- Only production inputs are accepted; the release selector is always v1. -/
structure PrepareArgs where
  tree? : Option System.FilePath := none
  evidence? : Option System.FilePath := none
  policy? : Option System.FilePath := none
  at? : Option String := none
  out? : Option System.FilePath := none
  heath? : Option System.FilePath := none
  links? : Option System.FilePath := none
  work? : Option System.FilePath := none
  binders? : Option System.FilePath := none
  dryRun : Bool := false
  deriving Inhabited

def releaseUsage : String :=
  "usage: v1 release conditions | v1 release prepare TREE [--evidence E] [--policy P] [--at T] [--heath H] [--links L] [--work W] [--binders B] (--dry-run | --out DIR)"

/-- Parse the small release CLI without inheriting chain's fixture or base modes. -/
def parsePrepareArgs (args : List String) : Except String PrepareArgs := do
  let mut out : PrepareArgs := {}
  let mut rest := args
  let mut seen : Array String := #[]
  while !rest.isEmpty do
    match rest with
    | "--dry-run" :: rs =>
      if out.dryRun then throw "--dry-run given twice"
      out := { out with dryRun := true }
      rest := rs
    | flag :: value :: rs =>
      if #["--evidence", "--policy", "--at", "--out", "--heath", "--links", "--work", "--binders"].contains flag then
        if seen.contains flag then throw s!"{flag} given twice"
        if value.isEmpty || value.startsWith "--" then throw s!"{flag} needs a value"
        seen := seen.push flag
        let p := some (System.FilePath.mk value)
        out := match flag with
          | "--evidence" => { out with evidence? := p }
          | "--policy" => { out with policy? := p }
          | "--at" => { out with at? := some value }
          | "--out" => { out with out? := p }
          | "--heath" => { out with heath? := p }
          | "--links" => { out with links? := p }
          | "--work" => { out with work? := p }
          | _ => { out with binders? := p }
        rest := rs
      else
        if flag.startsWith "-" then throw s!"unknown option: {flag}"
        if out.tree?.isSome then throw s!"unexpected extra argument: {flag}"
        out := { out with tree? := some (System.FilePath.mk flag) }
        rest := rest.tail!
    | [x] =>
      if x.startsWith "-" then throw s!"unknown or valueless option: {x}"
      if out.tree?.isSome then throw s!"unexpected extra argument: {x}"
      out := { out with tree? := some (System.FilePath.mk x) }
      rest := []
    | [] => break
  if out.tree?.isNone then throw "TREE is required"
  if out.dryRun == out.out?.isSome then throw "choose exactly one of --dry-run and --out DIR"
  return out

private def printJudgement (facts : RunFacts) : IO (Array Verdict × Array Finding) := do
  let (vs, unknown) := judgeAll conditions facts
  for v in vs do IO.println (conditionLine v)
  for f in unknown do IO.println (unclassifiedLine f)
  for line in gateFindingLines facts.edges facts.results do IO.println line
  if facts.badInput?.isNone then
    for line in deferredLines conditions facts.edges facts.results
        (fun check => (V1.Controls.allControls.find? (fun c => c.routes.any (·.check == check))).map (·.id)) do IO.println line
  IO.println (prepareSummary vs unknown)
  return (vs, unknown)

private def badInput (cls : BadInputClass) (msg : String) : IO UInt32 := do
  let _ ← printJudgement { badInput? := some (cls, msg) }
  return 2

private def existsEntry (p : System.FilePath) : IO Bool := do
  try
    let _ ← p.symlinkMetadata
    return true
  catch e =>
    match e with
    | .noFileOrDirectory .. => return false
    | _ => throw e

/-- Refuse output and scratch aliases before evaluation, so scratch cannot alter a packet or the tree. -/
def checkPaths (a : PrepareArgs) (tree work : System.FilePath) : IO (Except String Unit) := do
  if !(← isPathDir tree) then return .error s!"not a directory: {tree}"
  let ctl := controlsWorkDir work
  let packets := #[a.evidence?, a.policy?, a.heath?].filterMap id
  for w in #[work, ctl] do
    if ← pathsOverlapOrSame tree w then return .error s!"scratch {w} overlaps tree {tree}"
    for p in packets do
      if ← pathsOverlapOrSame p w then return .error s!"scratch {w} overlaps input {p}"
  for i in [:packets.size] do
    for j in [i+1:packets.size] do
      if ← pathsOverlapOrSame packets[i]! packets[j]! then return .error "outside input directories overlap"
  if let some out := a.out? then
    if ← existsEntry out then return .error s!"--out {out} already exists"
    for p in #[tree, work, ctl] ++ packets do
      if ← pathsOverlapOrSame out p then return .error s!"--out {out} overlaps {p}"
  return .ok ()

/-- Refuse to prepare when the evidence packet already holds a receipt, decision or owner word (R664.8). -/
def checkUnpreparedPacket (ev : System.FilePath) : IO (Except String Unit) := do
  for rel in #["release/PRIVATE-RUN.toml", "release/DECISION.toml", "release/OWNER-WORD.toml"] do
    if ← existsEntry (ev / rel) then
      return .error s!"evidence/{rel} already exists"
  return .ok ()

/-- After printing the judgement, an IO failure is a refusal, not another evaluation report. -/
def afterJudgement (action : IO UInt32) : IO UInt32 := do
  try action
  catch e =>
    IO.println s!"REFUSED IO error: {e}"
    return 2

/-- One production evaluation, in chainTreeImpl's order, with the call log retained (R664.8).
    The only writes beyond the chain's scratch are the receipt and decision after all writer guards pass. -/
def runPrepare (args : List String) : IO UInt32 := do
  let a ← match parsePrepareArgs args with
    | .ok a => pure a
    | .error e => return ← badInput .input s!"{e}; {releaseUsage}"
  let tree := a.tree?.getD (System.FilePath.mk ".")
  if !(← isPathDir tree) then return ← badInput .input s!"not a directory: {tree}"
  let work ← match a.work? with | some w => pure w | none => defaultWorkDir tree
  match ← checkPaths a tree work with
  | .error e => return ← badInput .input e
  | .ok _ => pure ()
  let linksPath ← match ← resolveLinksPath tree a.links? with
    | .ok p => pure p
    | .error e => return ← badInput .input e
  let specs ← match ← parseLinksToml linksPath with
    | .ok s => pure s
    | .error e => return ← badInput .input e
  if let some d := mapDrift specs then return ← badInput .map s!"{linksPath}: map drift: {d}"
  let gaps := coverage conditions specs
  if !gaps.isEmpty then return ← badInput .map (String.intercalate "; " gaps.toList)
  let inputs : InputOpts := {
    heath? := a.heath?, evidence? := a.evidence?, policy? := a.policy?, at? := a.at?,
    release? := some "v1", fixtureMode := false }
  let ctx ← match ← buildChainCtx tree work a.heath? true none a.binders? {} inputs with
    | .ok c => pure c
    | .error e => return ← badInput .input e
  -- Include any default installed inputs selected by the public resolver in the path guards.
  match ← checkPaths { a with evidence? := ctx.inputs.evidence?, policy? := ctx.inputs.policy?, heath? := ctx.inputs.heath.dir? } tree work with
  | .error e => return ← badInput .input e
  | .ok _ => pure ()
  let (topo, edges) ← match expandGraph specs ctx.units (computeDynamicEdgeDeps ctx) true false with
    | .ok g => pure g
    | .error e => return ← badInput .input e
  let deferralErrors := deferralGaps conditions edges
  if !deferralErrors.isEmpty then return ← badInput .map (String.intercalate "; " deferralErrors.toList)
  let atS := a.at?.getD ""
  let (ctlLines, report?) ← match ← proveReleaseControls (controlsWorkDir work) atS with
    | .ok r => pure r
    | .error e => return ← badInput .controls e
  for line in ctlLines do IO.println line
  let deferred := deferredEdgeIds conditions edges
  let (results, log) ← evaluateEdgesGateLast ctx topo edges false report? deferred
  let report := evaluateGraphDeferring deferred topo edges results
  let (vs, unknown) ← printJudgement (RunFacts.ofChainReport report)
  return ← afterJudgement do
    if a.dryRun then return if ready vs unknown then 0 else 1
    if !writable vs unknown then return 1
    let inp := CoreIn.ofCtx ctx
    let some ev := inp.evidence?
      | do IO.println "REFUSED missing --evidence"; return 1
    match ← checkUnpreparedPacket ev with
    | .error e =>
      IO.println s!"REFUSED {e}"
      return 1
    | .ok _ => pure ()
    let out := a.out?.getD (System.FilePath.mk ".")
    let (v1Sha, linksSha) ← match ← X10.computeCheckerDigests with
      | .ok p => pure p
      | .error f => IO.println s!"REFUSED {f.key}: {f.msg}"; return 2
    let treeSha ← match ← X10.candidateTreeSha256 tree with
      | .ok s => pure s
      | .error e => IO.println s!"REFUSED {e}"; return 2
    let manifest ← try IO.FS.readBinFile (tree / "MANIFEST.tsv") catch e => do
      IO.println s!"REFUSED MANIFEST.tsv: {e}"
      return 2
    if manifest.isEmpty then
      IO.println "REFUSED MANIFEST.tsv is empty"
      return 2
    let inventory ← match ← X10.collectSourceInventory inp with
      | .ok xs => pure xs
      | .error fs =>
        IO.println s!"REFUSED {String.intercalate "; " (fs.map (fun f => s!"{f.key}: {f.msg}")).toList}"
        return 2
    let facts := { X10.ReleaseFacts.ofChainReport report report? (some log) (some v1Sha) (some linksSha) with
      deferredEdgeIds := deferred }
    let prepared ← match prepareTexts facts treeSha (Base.Sha256.digest manifest) atS inventory with
      | .ok p => pure p
      | .error why =>
        for w in why do IO.println s!"REFUSED {w}"
        return 1
    -- Recheck immediately before creating the new output, after every refusal that can be decided without writes.
    match ← checkPaths { a with evidence? := ctx.inputs.evidence?, policy? := ctx.inputs.policy?, heath? := ctx.inputs.heath.dir? } tree work with
    | .error e => IO.println s!"REFUSED {e}"; return 2
    | .ok _ => pure ()
    IO.FS.createDirAll out
    IO.FS.writeFile (out / "PRIVATE-RUN.toml") prepared.receipt
    IO.FS.writeFile (out / "DECISION.toml") prepared.decision
    IO.println s!"PREPARED tree_sha256={prepared.treeSha256} controls_sha256={prepared.controlsSha256} decision_sha256={prepared.decisionSha256}"
    return 0

/-- Print the executable list or prepare from one production evaluation (R771.7, T15). -/
def runRelease (args : List String) : IO UInt32 := do
  try
    match args with
    | ["conditions"] =>
      for line in conditionsLines do IO.println line
      return 0
    | "prepare" :: rest => runPrepare rest
    | _ => badInput .input releaseUsage
  catch e => badInput .input s!"IO error: {e}"

end V1.Release
