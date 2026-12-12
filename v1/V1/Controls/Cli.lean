import V1.Common
import V1.Chain.Types
import V1.Chain.Controls
import V1.Controls.Core
import V1.Controls.All
import V1.Controls.Registry

/-!
# `v1 control`: a control on its own (E1; GF-01)

- `v1 control prove [ID...] [--root DIR]`: the PRESENT proof of tier-file controls on their own fixtures, without
  `lake`, through the edge function the engine registers (`proveControls`). A control asked for by id that cannot be
  proved here (a tier-lean route, or ABSENT) is `UNPROVED` and the exit is 1; with no id, every all-tier-file control,
  and none to prove is exit 2. Exit 0 only when every one proved is PRESENT.
- `v1 control run ID TREE [--heath DIR] [--evidence DIR] [--policy DIR] [--at ISO] [--release NAME] [--fixture]
  [--unit I.n] [--legacy-lines]`: one control's tier-file checks on a tree (file level, no `lake`); one line per finding, then a
  verdict line. A unit the tree does not hold is exit 2; a control with tier-lean checks is run in part and the
  verdict line says so. Exit 0 green, 1 red, 124 timeout, 2 bad input.
- `v1 control emit controls|links`: the generated `chain/CONTROLS.toml` or `chain/LINKS.toml` text.
- `v1 control lint [--src DIR]`: the registry's guards; each control file's core section names nothing of the
  engine; `All.lean` lists exactly the files in `V1/Controls/`; each legacy key the grammar would refuse is listed.
- `v1 control compare [--controls FILE] [--links FILE] [--allow FILE]`: the complete generated registry (every
  control, every edge, unowned and not-yet-moved included, and the edges' order) against a hand-written one. Every
  new, removed or changed record is a difference, except the exact field changes `--allow` lists; an allowance that
  matches nothing is a difference too. Exit 0 only with no difference.
-/

namespace V1.Controls

open V1.Chain

private def interfaceFiles : List String := ["Core.lean", "Adapt.lean", "All.lean", "Registry.lean", "Cli.lean", "Authors.lean"]

private def findControl? (id : String) : Option Control :=
  allControls.find? (·.id == id)

private def proveCmd (args : List String) : IO UInt32 := do
  let mut root := System.FilePath.mk "."
  let mut ids : Array String := #[]
  let mut rest := args
  while !rest.isEmpty do
    match rest with
    | "--root" :: d :: rs => root := System.FilePath.mk d; rest := rs
    | x :: rs =>
      if x.startsWith "-" then
        eprintln s!"unknown option: {x}"; return Outcome.badInput.exitCode
      ids := ids.push x; rest := rs
    | [] => break
  let (o, lines) ← proveControls allControls ids root
  for ln in lines do IO.println ln
  return o.exitCode

/-- Rendering only: FIX6C's legacy bridge keeps timeout entries inside findings to preserve
    exact edge-result order. Count and display those entries as unfinished work, without
    changing the raw result passed to adapters or a legacy-summary callback. -/
private def reportingOut (out : CoreOut) : CoreOut :=
  { findings := out.findings.filter (fun f => !f.key.startsWith "timeout:")
    timeouts := (CoreOut.ofLegacy (out.findings.filter (·.key.startsWith "timeout:"))).timeouts ++ out.timeouts }

private def runCmd (args : List String) : IO UInt32 := do
  let mut opts : InputOpts := {}
  let mut pos : Array String := #[]
  let mut unit? : Option String := none
  let mut legacyLines := false
  let mut rest := args
  while !rest.isEmpty do
    match rest with
    | "--heath" :: d :: rs => opts := { opts with heath? := some (System.FilePath.mk d) }; rest := rs
    | "--evidence" :: d :: rs => opts := { opts with evidence? := some (System.FilePath.mk d) }; rest := rs
    | "--policy" :: d :: rs => opts := { opts with policy? := some (System.FilePath.mk d) }; rest := rs
    | "--at" :: t :: rs => opts := { opts with at? := some t }; rest := rs
    | "--release" :: r :: rs => opts := { opts with release? := some r }; rest := rs
    | "--unit" :: u :: rs => unit? := some u; rest := rs
    | "--fixture" :: rs => opts := { opts with fixtureMode := true }; rest := rs
    | "--legacy-lines" :: rs => legacyLines := true; rest := rs
    | x :: rs =>
      if x.startsWith "-" then
        eprintln s!"unknown option: {x}"; return Outcome.badInput.exitCode
      pos := pos.push x; rest := rs
    | [] => break
  let #[cid, treeS] := pos
    | eprintln "usage: v1 control run ID TREE [--heath DIR] [--evidence DIR] [--policy DIR] [--at ISO] [--release NAME] [--fixture] [--unit I.n] [--legacy-lines]"
      return Outcome.badInput.exitCode
  let some c := findControl? cid
    | eprintln s!"unknown control '{cid}'"; return Outcome.badInput.exitCode
  if c.cores.isEmpty then
    eprintln s!"{cid} has no tier-file check: run it through v1 chain"
    return Outcome.badInput.exitCode
  let inp ← match ← loadControlInputs c (System.FilePath.mk treeS) opts with
    | .ok i => pure i
    | .error e => eprintln e; return Outcome.badInput.exitCode
  if let some uid := unit? then
    if !(inp.units.any (·.short == uid)) then
      eprintln s!"--unit {uid}: not a unit of {treeS} (units: {String.intercalate " " (inp.units.map (·.short)).toList})"
      return Outcome.badInput.exitCode
  let leanChecksOf := (c.edges.filter fun e => e.status == .built && c.tierOf e.check == .lean).map (·.check)
  let mut nFind := 0
  let mut nTime := 0
  let mut nRun := 0
  let mut redNodes : Std.HashSet String := {}
  let mut units : Std.HashSet String := {}
  let mut allOut : CoreOut := {}
  let mut outLines : Array String := #[]
  for (check, fc) in c.cores do
    let some edge := c.edges.find? (·.check == check)
      | eprintln s!"{cid}: core '{check}' has no edge"; return Outcome.badInput.exitCode
    match fc with
    | .global run =>
      nRun := nRun + 1
      let out ← run inp
      allOut := allOut ++ out
      let out := reportingOut out
      for f in out.findings do
        outLines := outLines.push s!"FINDING {edge.toPat} {check} [{f.key}]: {f.msg}"
        nFind := nFind + 1; redNodes := redNodes.insert edge.toPat
      for t in out.timeouts do
        outLines := outLines.push s!"TIMEOUT {edge.toPat} {check} timeout:{t.step}: {t.msg}"
        nTime := nTime + 1
    | .unit run =>
      for u in inp.units do
        if unit?.all (· == u.short) then
          nRun := nRun + 1
          units := units.insert u.short
          let node := substUnitTemplate edge.toPat u
          let out ← run inp u
          allOut := allOut ++ out
          let out := reportingOut out
          for f in out.findings do
            outLines := outLines.push s!"FINDING {node} {check} [{f.key}]: {f.msg}"
            nFind := nFind + 1; redNodes := redNodes.insert node
          for t in out.timeouts do
            outLines := outLines.push s!"TIMEOUT {node} {check} timeout:{t.step}: {t.msg}"
            nTime := nTime + 1
  if nRun == 0 then
    eprintln s!"{cid}: no check ran on {treeS}"
    return Outcome.badInput.exitCode
  let code := (if nFind > 0 then Outcome.fail else if nTime > 0 then Outcome.timeout "step" else Outcome.pass).exitCode
  if legacyLines then
    -- L6: the old program's words, for the parity comparison only (the exit code is the control's own).
    let report := reportingOut allOut
    for f in report.findings do IO.println f.msg
    for t in report.timeouts do IO.println s!"TIMEOUT {t.step}: {t.msg}"
    if let some summ := c.legacySummary? then IO.println (← summ inp allOut)
    return code
  for ln in outLines do IO.println ln
  let verdict := if nFind > 0 then (if nTime > 0 then "RED + UNCHECKED: TIMEOUT" else "RED")
    else if nTime > 0 then "UNCHECKED: TIMEOUT" else "GREEN"
  let scope := if leanChecksOf.isEmpty then ""
    else s!" (file checks only; tier lean not run: {String.intercalate ", " leanChecksOf.toList}; not the control's verdict)"
  IO.println s!"control {cid}{scope}: {units.size} units, {redNodes.size} red nodes, {nFind} findings, {nTime} timeouts; {verdict}"
  return code

private def lintCmd (args : List String) : IO UInt32 := do
  let src := match args with
    | ["--src", d] => System.FilePath.mk d
    | _ => System.FilePath.mk "V1/Controls"
  let mut errs := registryLint allControls allChecks unownedEdges notMovedEdges notMovedAllowed
  if !(← isPathDir src) then
    eprintln s!"not a directory: {src}"; return Outcome.badInput.exitCode
  let files := (← walkRegularFiles src).filter fun f => f.endsWith ".lean" && !f.contains '/'
  let ctrlFiles := files.filter fun f => !interfaceFiles.contains f
  for f in ctrlFiles do
    let fid := String.ofList (f.toList.take (f.length - 5))
    if !(allControls.any fun c => (c.id.replace "-" "") == fid) then
      errs := errs.push s!"V1/Controls/{f}: not listed in All.lean"
    match ← readUtf8File (src / f) with
    | .error e => errs := errs.push s!"V1/Controls/{f}: {e}"
    | .ok txt => if let some why := coreSectionLint txt then errs := errs.push s!"V1/Controls/{f}: {why}"
  for c in allControls do
    if !(ctrlFiles.contains s!"{c.id.replace "-" ""}.lean") then
      errs := errs.push s!"{c.id}: listed in All.lean, no file V1/Controls/{c.id.replace "-" ""}.lean"
  let mut legacy := 0
  for c in allControls do
    for k in (c.routes.map (·.key)) ++ (c.plants.map (·.key)) do
      if c.legacyCauses.contains (keyCause k) || c.legacyCauses.contains "*" then
        if let some why := keyLint k then
          IO.println s!"LEGACY {c.id} {k}: {why}"
          legacy := legacy + 1
  for e in errs do IO.println s!"LINT {e}"
  IO.println s!"control lint: {allControls.size} controls, {ctrlFiles.size} files, {errs.size} errors, {legacy} legacy keys listed"
  return (if errs.isEmpty then Outcome.pass else Outcome.fail).exitCode

/-! ## compare (hole 9) -/

/-- One allowed field change: `control <ID> <field>` or `edge <ID> <field>`. -/
structure Allowance where
  kind : String
  id : String
  field : String
  deriving BEq, Inhabited

def parseAllowances (txt : String) : Except String (Array Allowance) := do
  let mut out : Array Allowance := #[]
  for raw in txt.splitOn "\n" do
    let ln := trimStr raw
    if ln.isEmpty || ln.startsWith "#" then continue
    match (ln.splitOn " ").filter (!·.isEmpty) with
    | [k, id, f] =>
      if k != "control" && k != "edge" then throw s!"allowance '{ln}': kind must be control or edge"
      out := out.push { kind := k, id, field := f }
    | _ => throw s!"allowance '{ln}': expected '<control|edge> <ID> <field>'"
  return out

private def statusLabel (s : EdgeStatus) : String := if s == .built then "built" else "missing"

/-- The complete comparison of a generated registry with a hand-written one: both id sets, every field, the routes,
    the edges' order. Lines and the number of differences (an allowed field change is listed, not counted; an
    allowance that matches no actual difference is counted). -/
def compareRegistry (genCtrls : Array Control) (genEdges : Array EdgeDecl) (oldCtrls : Array ControlSpec)
    (oldEdges : Array EdgeSpec) (allow : Array Allowance := #[]) (fix5Baseline : Bool := false) : Array String × Nat := Id.run do
  if fix5Baseline && oldCtrls.any (fun c => !c.folds.isEmpty || !c.plants.isEmpty || c.routes.any (!·.tier.isEmpty)) then
    return (#["DIFF --fix5-baseline requires the immutable FIX5 format, without E1 fields"], 1)
  let mut lines : Array String := #[]
  let mut diffs := 0
  let mut used : Array Allowance := #[]
  -- controls, both ways
  for c in genCtrls do
    let some o := oldCtrls.find? (·.id == c.id)
      | lines := lines.push s!"NEW control {c.id}"; diffs := diffs + 1; continue
    let mut fs : Array (String × String × String) := #[
      ("family", c.family, o.family), ("scope", c.scope, o.scope), ("control", c.control, o.control),
      ("red_when", c.redWhen, o.redWhen), ("upstream", c.upstream, o.upstream), ("release", c.release, o.release),
      ("note", c.note, o.note), ("routes", toString c.routes.size, toString o.routes.size)]
    if !fix5Baseline then
      fs := fs ++ #[("folds", toString c.folds, toString o.folds),
        ("plants", toString c.plants.size, toString o.plants.size)]
      for i in [0:min c.plants.size o.plants.size] do
        let p := c.plants[i]!
        let op := o.plants[i]!
        fs := fs ++ #[(s!"plant{i + 1}.check", p.check, op.check),
          (s!"plant{i + 1}.fixture", p.fixture, op.fixture), (s!"plant{i + 1}.expect_target", p.target, op.target),
          (s!"plant{i + 1}.expect_key", p.key, op.key), (s!"plant{i + 1}.tier", (c.tierOf p.check).label, op.tier)]
    for i in [0:min c.routes.size o.routes.size] do
      let r := c.routes[i]!
      let orr := o.routes[i]!
      let p := if c.routes.size == 1 then "" else s!"route{i + 1}."
      if !fix5Baseline then fs := fs.push (s!"{p}tier", (c.tierOf r.check).label, orr.tier)
      fs := fs ++ #[(s!"{p}check", r.check, orr.check), (s!"{p}clean_fixture", r.clean, orr.cleanFixture),
        (s!"{p}plant_fixture", r.plant, orr.plantFixture), (s!"{p}expect_target", r.target, orr.expectTarget),
        (s!"{p}expect_key", r.key, orr.expectKey), (s!"{p}expect_key_prefix", r.keyPrefix, orr.expectKeyPrefix)]
    let mut same := true
    for (f, g, h) in fs do
      if g != h then
        same := false
        let a : Allowance := { kind := "control", id := c.id, field := f }
        if allow.contains a then
          lines := lines.push s!"ALLOWED control {c.id} {f}: generated '{g}' vs file '{h}'"
          used := used.push a
        else
          lines := lines.push s!"DIFF control {c.id} {f}: generated '{g}' vs file '{h}'"
          diffs := diffs + 1
    if same then lines := lines.push s!"SAME control {c.id}"
  for o in oldCtrls do
    if !(genCtrls.any (·.id == o.id)) then
      lines := lines.push s!"REMOVED control {o.id} (in the file, generated by no control)"; diffs := diffs + 1
  -- edges, both ways, every field
  for (e, i) in genEdges.toList.zipIdx do
    let some oe := oldEdges.find? (·.id == e.id)
      | lines := lines.push s!"NEW edge {e.id} (place {i + 1})"; diffs := diffs + 1; continue
    let fs : Array (String × String × String) := #[
      ("from", toString e.fromPats, toString oe.fromPats), ("to", e.toPat, oe.toPat), ("check", e.check, oe.check),
      ("status", statusLabel e.status, statusLabel oe.status), ("note", e.note, oe.note)]
    let mut same := true
    for (f, g, h) in fs do
      if g != h then
        same := false
        let a : Allowance := { kind := "edge", id := e.id, field := f }
        if allow.contains a then
          lines := lines.push s!"ALLOWED edge {e.id} {f}: generated '{g}' vs file '{h}'"
          used := used.push a
        else
          lines := lines.push s!"DIFF edge {e.id} {f}: generated '{g}' vs file '{h}'"
          diffs := diffs + 1
    if same then lines := lines.push s!"SAME edge {e.id} (order {e.order})"
  for oe in oldEdges do
    if !(genEdges.any (·.id == oe.id)) then
      lines := lines.push s!"REMOVED edge {oe.id} (in the file, generated by no control)"; diffs := diffs + 1
  -- order: the common edges must come in the same order (the first failing in-edge names a node's cause)
  let genOrder := (genEdges.map (·.id)).filter fun id => oldEdges.any (·.id == id)
  let oldOrder := (oldEdges.map (·.id)).filter fun id => genEdges.any (·.id == id)
  if genOrder != oldOrder then
    let i := ((genOrder.zip oldOrder).toList.findIdx? fun (a, b) => a != b).getD 0
    lines := lines.push s!"ORDER edges differ from place {i + 1}: generated '{genOrder[i]?.getD "-"}' vs file '{oldOrder[i]?.getD "-"}'"
    diffs := diffs + 1
  for a in allow do
    if !used.contains a then
      lines := lines.push s!"STALE allowance {a.kind} {a.id} {a.field}: no such difference"; diffs := diffs + 1
  lines := lines.push s!"control compare: {genCtrls.size} controls, {genEdges.size} edges generated; {diffs} differences"
  return (lines, diffs)

private def compareCmd (args : List String) : IO UInt32 := do
  let mut ctrlP := System.FilePath.mk "chain/CONTROLS.toml"
  let mut linksP := System.FilePath.mk "chain/LINKS.toml"
  let mut allowP? : Option System.FilePath := none
  let mut fix5Baseline := false
  let mut rest := args
  while !rest.isEmpty do
    match rest with
    | "--controls" :: f :: rs => ctrlP := System.FilePath.mk f; rest := rs
    | "--links" :: f :: rs => linksP := System.FilePath.mk f; rest := rs
    | "--allow" :: f :: rs => allowP? := some (System.FilePath.mk f); rest := rs
    | "--fix5-baseline" :: rs => fix5Baseline := true; rest := rs
    | x :: _ => eprintln s!"unknown argument: {x}"; return Outcome.badInput.exitCode
    | [] => break
  let oldCtrls ← match ← parseControlsToml ctrlP with
    | .ok cs => pure cs
    | .error e => eprintln e; return Outcome.badInput.exitCode
  let oldEdges ← match ← parseLinksToml linksP with
    | .ok es => pure es
    | .error e => eprintln e; return Outcome.badInput.exitCode
  let allow ← match allowP? with
    | none => pure #[]
    | some p =>
      match ← readUtf8File p with
      | .error e => eprintln e; return Outcome.badInput.exitCode
      | .ok txt =>
        match parseAllowances txt with
        | .ok a => pure a
        | .error e => eprintln s!"{p}: {e}"; return Outcome.badInput.exitCode
  let (lines, diffs) := compareRegistry allControls generatedEdges oldCtrls oldEdges allow fix5Baseline
  for ln in lines do IO.println ln
  return (if diffs == 0 then Outcome.pass else Outcome.fail).exitCode

def runControl (args : List String) : IO UInt32 := do
  match args with
  | "prove" :: rest => proveCmd rest
  | "run" :: rest => runCmd rest
  | ["emit", "controls"] => IO.print (emitControlsToml allControls); return 0
  | ["emit", "links"] => IO.print (emitLinksToml allControls (notMovedEdges ++ unownedEdges)); return 0
  | "lint" :: rest => lintCmd rest
  | "compare" :: rest => compareCmd rest
  | _ =>
    eprintln "usage: v1 control <prove|run|emit|lint|compare> ..."
    return Outcome.badInput.exitCode

end V1.Controls
