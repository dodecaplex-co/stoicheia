import V1.Common
import V1.Prove
import V1.Agree
import V1.Controls.Core
import V1.Controls.Adapt

/-!
# E03: axioms: only the admitted 42, homed in Foundations, text as admitted

Tier `lean` (global, with lazy `f.kernel`). Moved verbatim from FIX6C `V1/Chain/Checks.lean`
(`checkFoundationsLock`).

s5-smallest-e (S5 b01 review, astra): `Certificate/axioms.lock` is read first and fail closed (`readTreeInput`), a
lock that does not parse is `input_malformed`, one with no axiom `input_empty`; on a clean build the kernel outcomes
of the foundation modules count too; `timeout:` entries are timeouts beside the findings (`splitTimeouts`). Which
lock is the admitted one is not decided here: no pin of the admitted 42 is among this control's inputs. Axioms
declared in a unit, in `Audit` or in `Elements.Companions` are E04's (`decl_ax`), X05's (`audit_ax`) and X01's
(`decl_ax`), not this check's.

s5-w2-e (S5 wave 2, the r44 reads): the other declared inputs (`Certificate/Facts.lean`, `Elements.lean`,
`Elements/Foundations/**`) are read first and fail closed too, and a timeout the facts hold stays beside an input
finding; on a clean build a kernel run that checked no foundation module is `leanchecker:Elements.Foundations`; a key
segment taken from a name or an error is hashed when it would be empty or `E03` (`segSafe`). The lock the engine
parsed into the facts (`parseLockData`, before the core) is read by the shared producer, not here.
-/

namespace V1.Controls.E03

open V1.Chain
open V1.Controls

/-! ## Core -/

structure Facts where
  foundationBuildTimedOut : Bool
  foundationBuildOk : Bool
  foundationBuildLog : String
  failedBuildMods : Std.HashMap String String
  timedOutMods : Std.HashSet String
  lockErr? : Option String
  lockData? : Option LockData
  envAuditTimedOut : Bool
  envAuditErr? : Option String
  envAudit? : Option EnvAudit
  buildOk : Bool
  sorryMods : Std.HashSet String
  sorryDeclMods : Array (String × String)
  nonUnitAuditReachedSorry : Bool
  declaredAxiomMods : Std.HashMap String String
  factsOutcome : StepOutcome
  freshFacts? : Option Base.Value
  buildTimedOut : Bool
  vocabMap : Std.HashMap String String
  nameGatherErrs : Array String
  nameChecks : Array NameCheck
  envNames : Std.HashSet String
  kernel : IO ChainKernelState

private def isUnitPropMod (units : Array BookIUnit) (mod : String) : Bool :=
  units.any fun u => mod == s!"Elements.BookI.Prop{pad2 u.num}"

private def isUnitOrAuditOrCompSorryLine (units : Array BookIUnit) (line : String) : Bool :=
  let hasUnitPath := units.any fun u =>
    containsSub line s!"Elements/BookI/Prop{pad2 u.num}.lean"
  hasUnitPath ||
  containsSub line "Audit/" || containsSub line "Audit.lean" ||
  containsSub line "Elements/Companions.lean" ||
  containsSub line "Elements/BookII/" || containsSub line "Elements/BookIII/"

private def containsFoundationSorryWarning (units : Array BookIUnit) (buildOk : Bool) (log : String) : Bool :=
  if !buildOk then
    containsSorryWarning log
  else
    let lines := (log.replace "\r\n" "\n").splitOn "\n"
    lines.any fun rawLine =>
      let ln := trimStr rawLine
      containsSorryWarning ln && !isUnitOrAuditOrCompSorryLine units ln

/-- S5 fix loop (s5-smallest-e; the same reader in E01, E03, E06, E09, E12, E16, E17 and X05, the shared layer being
    outside the step): a declared tree input, read fail closed. Absent → `input_missing:<rel>`; a symlink at any
    component below the tree root, a non-directory on the way, or a last entry that is not a regular file (a FIFO, a
    device) → `input_unreadable:<rel>`, never opened; invalid UTF-8 or a short read → `input_unreadable:<rel>`; over
    `limit` bytes, or a carriage return when `noCR` → `input_malformed:<rel>`; empty or blank → `input_empty:<rel>`.
    The root itself may be an alias: the walk starts from its real path (as `readOutside` does). -/
private def readTreeInput (tree : System.FilePath) (rel : String) (noCR : Bool := false)
    (limit : Nat := 16777216) : IO (Except Finding String) := do
  if rel.isEmpty || (System.FilePath.mk rel).isAbsolute || rel.contains '\\' || rel.contains '\x00' ||
      (rel.splitOn "/").any (fun s => s.isEmpty || s == "." || s == "..") then
    return .error (inputUnreadable rel s!"{rel}: not a canonical tree path")
  try
    let mut p ← IO.FS.realPath tree
    let parts := (rel.splitOn "/").toArray
    let mut size := 0
    for i in [:parts.size] do
      p := p / parts[i]!
      let m ← try p.symlinkMetadata catch e =>
        match e with
        | .noFileOrDirectory .. => return .error (inputMissing rel s!"missing {rel}")
        | _ => return .error (inputUnreadable rel s!"{rel}: cannot stat")
      if m.type == .symlink then return .error (inputUnreadable rel s!"{rel}: a symlink on its path")
      if i + 1 < parts.size then
        if m.type != .dir then return .error (inputUnreadable rel s!"{rel}: a non-directory on its path")
      else
        if m.type != .file then return .error (inputUnreadable rel s!"{rel}: not a regular file")
        size := m.byteSize.toNat
    if size > limit then return .error (inputMalformed rel s!"{rel}: over {limit} bytes")
    let bytes ← IO.FS.withFile p .read fun h => h.read (size + 1).toUSize
    if bytes.size != size then return .error (inputUnreadable rel s!"{rel}: short or changed read")
    let some txt := String.fromUTF8? bytes | return .error (inputUnreadable rel s!"{rel}: invalid UTF-8")
    if noCR && txt.contains '\r' then return .error (inputMalformed rel s!"carriage return in {rel}")
    if (trimStr txt).isEmpty then return .error (inputEmpty rel s!"{rel}: empty")
    return .ok txt
  catch e =>
    match e with
    | .noFileOrDirectory .. => return .error (inputMissing rel s!"missing {rel}")
    | _ => return .error (inputUnreadable rel s!"{rel}: unreadable")

/-- s5-smallest-e (the same in E03, E16 and X05): a FIX5 body's `timeout:<step>[:...]` entries are timeouts, never
    findings, even beside a red (`CoreOut` keeps the two apart; `ofLegacy` kept them inside `findings` then). The
    steps are those `CoreOut.ofLegacy` gives the timeout entries alone. -/
private def splitTimeouts (fs : Array Finding) : CoreOut :=
  { findings := fs.filter (fun f => !f.key.startsWith "timeout:")
    timeouts := (CoreOut.ofLegacy (fs.filter (·.key.startsWith "timeout:"))).timeouts }

private def isFoundationMod (m : String) : Bool :=
  m == "Elements.Foundations" || m.startsWith "Elements.Foundations."

/-- s5-w2-e (S5 wave 2, E03 hole 1): a key segment taken from an axiom, declaration or cited name, or from an error,
    is its tagged hash when it is empty or holds an empty colon segment or one equal to the control id `E03`; an
    ordinary name is itself. -/
private def segSafe (s : String) : String :=
  if s.isEmpty || (s.splitOn ":").any (fun seg => seg.isEmpty || seg == "E03") then hashAnchor s else s

/-- s5-w2-e (S5 wave 2, E03 hole 3): the declared inputs besides the lock (`control.inputs`), read fail closed:
    `Certificate/Facts.lean` and `Elements.lean` as files (`readTreeInput`); `Elements/Foundations/**` as a real
    directory (absent → `input_missing`, a symlink or file there → `input_unreadable`, nothing in it → `input_empty`)
    whose every entry is a regular file (a symlink or FIFO → `input_unreadable:<path>`, never opened) and whose every
    `.lean` file is read as an input (empty → `input_empty:<path>`). -/
private def otherInputErrs (tree : System.FilePath) : IO (Array Finding) := do
  let mut errs : Array Finding := #[]
  for rel in #["Certificate/Facts.lean", "Elements.lean"] do
    if let .error e ← readTreeInput tree rel then errs := errs.push e
  let fdRel := "Elements/Foundations"
  let root ← try IO.FS.realPath tree catch _ => pure tree
  let mut p := root
  for seg in fdRel.splitOn "/" do
    p := p / seg
    let m ← try p.symlinkMetadata catch e =>
      match e with
      | .noFileOrDirectory .. => return errs.push (inputMissing fdRel s!"missing {fdRel}/")
      | _ => return errs.push (inputUnreadable fdRel s!"{fdRel}: cannot stat")
    if m.type != .dir then
      return errs.push (inputUnreadable fdRel s!"{fdRel}: a symlink or non-directory on its path")
  let entries? ← try pure (some (← walkTreeEntries p [] [] true)) catch _ => pure none
  let some entries := entries? | return errs.push (inputUnreadable fdRel s!"{fdRel}: cannot be walked")
  if !entries.any (fun (sub, kind) => kind == .file && sub.endsWith ".lean") then
    errs := errs.push (inputEmpty fdRel s!"{fdRel}: no Lean source file")
  for (sub, kind) in entries do
    let rel := s!"{fdRel}/{sub}"
    if kind != .file then
      errs := errs.push (inputUnreadable rel s!"{rel}: a symlink or special entry under {fdRel}")
    else if rel.endsWith ".lean" then
      if let .error e ← readTreeInput tree rel then errs := errs.push e
  return errs

/-- s5-w2-e (S5 wave 2, E03 hole 2): the timeouts the facts already hold (the foundation build, the lake build, the
    env probe), kept beside an input finding: a missing input is red, and a known timeout is not lost with it. -/
private def knownTimeouts (inp : CoreIn) (f : Facts) : Array StepTimeout := Id.run do
  let mut ts : Array StepTimeout := #[]
  if f.foundationBuildTimedOut then
    ts := ts ++ (splitTimeouts (foundationBuildTimeoutFindings inp.units f.failedBuildMods f.timedOutMods)).timeouts
  else if f.buildTimedOut then
    ts := ts.push { step := "build", msg := "timeout: lake build exceeded time limit" }
  if f.envAuditTimedOut then
    ts := ts.push { step := "env_audit", msg := "timeout: chain env probe exceeded time limit" }
  if let .timeout step msg := f.factsOutcome then ts := ts.push { step, msg }
  return ts

private def evalCore (inp : CoreIn) (f : Facts) : IO CoreOut := do
  let mut fs : Array Finding := #[]
  -- s5-smallest-e (S5 E03 F3, F6): the lock is a declared input: read first, fail closed (a symlinked `Certificate`
  -- or a FIFO is `input_unreadable`, never followed), before any build result.
  -- s5-w2-e (S5 wave 2, E03 holes 2, 3): then the other declared inputs (only once the lock reads: an unreadable lock
  -- is the one finding, as before); a known timeout stays beside either.
  let lockRel := "Certificate/axioms.lock"
  if let .error e ← readTreeInput inp.tree lockRel then
    return { findings := #[e], timeouts := knownTimeouts inp f }
  let inErrs ← otherInputErrs inp.tree
  if !inErrs.isEmpty then
    return { findings := inErrs, timeouts := knownTimeouts inp f }
  if f.foundationBuildTimedOut then
    return splitTimeouts (foundationBuildTimeoutFindings inp.units f.failedBuildMods f.timedOutMods)
  if !f.foundationBuildOk then
    fs := fs.push { key := "build", msg := s!"foundation lake build failed: {clipStr (trimStr f.foundationBuildLog) 80}" }
    return splitTimeouts fs
  let someUnitModFailed := f.failedBuildMods.toList.any fun (m, _) => isUnitPropMod inp.units m
  for (m, err) in f.failedBuildMods.toList do
    if !isUnitPropMod inp.units m && !isAuditMod m && m != "Elements.Companions" &&
        !m.startsWith "Elements.BookII" && !m.startsWith "Elements.BookIII" then
      if (m.startsWith "Elements.BookI." || m == "Elements") && someUnitModFailed then
        pure ()
      else if f.timedOutMods.contains m then
        fs := fs.push { key := s!"timeout:build:{m}", msg := s!"timeout: module {m} build exceeded time limit" }
      else
        fs := fs.push { key := s!"build:{m}", msg := s!"module {m} build failed: {clipStr (trimStr err) 80}" }
  if !fs.isEmpty then
    return splitTimeouts fs

  -- s5-smallest-e (S5 E03 F3): a lock that does not parse is `input_malformed`, one with no axiom `input_empty`.
  if let some le := f.lockErr? then
    return CoreOut.ofFindings #[inputMalformed lockRel le]
  let some lockData := f.lockData?
    | return CoreOut.ofFindings #[inputMissing lockRel s!"missing {lockRel}"]
  if lockData.axioms.isEmpty then
    return CoreOut.ofFindings #[inputEmpty lockRel s!"{lockRel}: [axioms] has no entry"]
  if f.envAuditTimedOut then
    return CoreOut.ofTimeout "env_audit" "timeout: chain env probe exceeded time limit"
  if let some ae := f.envAuditErr? then
    fs := fs.push { key := "env_audit", msg := ae }
    return splitTimeouts fs
  let some audit := f.envAudit?
    | return CoreOut.ofFindings #[{ key := "env_audit", msg := "missing env audit" }]

  -- s5-smallest-e (S5 E03 F4): the kernel is consulted on a clean build too (the edge's "clean build and
  -- leanchecker"); there, of the shipped roots, the foundation modules are this check's (units, Audit and Companions
  -- have their own controls, and the library root `Elements` imports the units).
  let ks ← f.kernel
  for (m, o) in ks.outcomes.toList do
    if (!f.buildOk && !isUnitPropMod inp.units m && !isAuditMod m && m != "Elements.Companions") ||
        (f.buildOk && isFoundationMod m) then
      match o with
      | .pass => pure ()
      | .timeout step msg =>
        fs := fs.push { key := s!"timeout:{step}:{m}", msg := s!"timeout: {msg}" }
      | .fail _ =>
        fs := fs.push { key := s!"leanchecker:{m}", msg := s!"leanchecker failed on {m}" }
  -- s5-w2-e (S5 wave 2, E03 hole 4): on a clean build the kernel must have checked a foundation module; outcomes
  -- holding none (empty, or only other roots) are no check of the foundations, never a pass.
  if f.buildOk && !ks.outcomes.toList.any (fun (m, _) => isFoundationMod m) then
    fs := fs.push { key := "leanchecker:Elements.Foundations", msg := "leanchecker checked no Elements.Foundations module" }

  if containsFoundationSorryWarning inp.units f.buildOk f.foundationBuildLog then
    fs := fs.push { key := "build_sorry", msg := "foundation build output reported sorry" }

  for m in f.sorryMods.toArray do
    if !isUnitPropMod inp.units m && !isAuditMod m && m != "Elements.Companions" then
      fs := fs.push { key := s!"sorry:{m}", msg := s!"sorry detected in non-unit module {m}" }

  for (declName, dm) in f.sorryDeclMods do
    if dm.isEmpty || (!isUnitPropMod inp.units dm && !isAuditMod dm && dm != "Elements.Companions") then
      let k := if dm.isEmpty then s!"sorry_decl:{segSafe declName}" else s!"sorry_decl:{segSafe dm}:{segSafe declName}"
      fs := fs.push { key := k, msg := s!"sorry detected in {declName} ({dm})" }

  let unitHasSorry := f.sorryMods.toArray.any (isUnitPropMod inp.units)
  if f.nonUnitAuditReachedSorry && !unitHasSorry then
    fs := fs.push { key := "sorry_reached:foundations", msg := "non-unit shipped declaration reaches sorryAx" }

  let mut fdAxioms : Array (String × String) := #[]
  for (axName, ty) in audit.declaredAxioms do
    let mod := f.declaredAxiomMods.getD axName ""
    if !isUnitPropMod inp.units mod && !isAuditMod mod && mod != "Elements.Companions" then
      fdAxioms := fdAxioms.push (axName, ty)
      if mod != "Elements.Foundations" && !mod.startsWith "Elements.Foundations." then
        fs := fs.push {
          key := s!"ax_home:{segSafe axName}",
          msg := s!"axiom {axName} declared in {if mod.isEmpty then "<unknown>" else mod}, expected Elements.Foundations.*"
        }

  let lockedNames := (lockData.axioms.map (·.1)).toList
  let actualNames := (fdAxioms.map (·.1)).toList
  let (extra, missing) := diffAxioms lockedNames actualNames
  for a in sortStrs extra.toArray do
    fs := fs.push { key := s!"extra_ax:{segSafe a}", msg := s!"extra non-unit axiom outside lock: {a}" }
  for a in sortStrs audit.extraReachedAxioms do
    fs := fs.push { key := s!"reached_ax:{segSafe a}", msg := s!"extra reached axiom outside lock: {a}" }
  for a in sortStrs missing.toArray do
    fs := fs.push { key := s!"missing_ax:{segSafe a}", msg := s!"missing locked axiom: {a}" }
  for (name, lType) in lockData.axioms do
    if let some (_, aType) := fdAxioms.find? (fun p => p.1 == name) then
      if aType != lType then
        fs := fs.push { key := s!"type:{segSafe name}", msg := s!"axiom type mismatch: {name}" }

  match f.factsOutcome, f.freshFacts? with
  | .pass, some fj =>
    let fStr := Base.Json.dump fj
    match checkFactsAgainstLock (Base.text fStr) lockData with
    | .error e => fs := fs.push { key := "facts_lock", msg := e }
    | .ok fc =>
      for ve in fc.vocabErrs do
        fs := fs.push { key := s!"vocab:{segSafe ve}", msg := ve }
  | .timeout step msg, _ =>
    fs := fs.push { key := s!"timeout:{step}", msg := msg }
  | .fail msg, _ =>
    if f.buildTimedOut then
      fs := fs.push { key := "timeout:build", msg := "timeout: lake build exceeded time limit" }
    else if f.buildOk then
      fs := fs.push { key := "facts_fail", msg := s!"Certificate/Facts.lean failed: {msg}" }
    else if let some lockedVocab := lockData.vocabulary? then
      let lNames := (lockedVocab.map (·.1)).toList
      let aNames := f.vocabMap.toList.map (·.1)
      let (_, vMissing) := diffAxioms lNames aNames
      for vm in sortStrs vMissing.toArray do
        fs := fs.push { key := s!"vocab:missing:{segSafe vm}", msg := s!"missing locked vocabulary: {vm}" }
      for (k, lDef) in lockedVocab do
        if let some aDef := f.vocabMap[k]? then
          if aDef != lDef then
            fs := fs.push { key := s!"vocab:mismatch:{segSafe k}", msg := s!"vocabulary definition mismatch: {k}" }
  | .pass, none =>
    fs := fs.push { key := "facts_fail", msg := "Certificate/Facts.lean produced no parsed facts" }

  let fdFiles := inp.nodeFiles.getD "foundations" #[]
  for err in hasNameGatherErrFor f.nameGatherErrs fdFiles do
    fs := fs.push { key := s!"name_gather:{segSafe err}", msg := err }
  for nc in f.nameChecks do
    if fdFiles.contains nc.rel then
      if !resolveInEnv f.envNames nc.extraNs nc.id && !nc.allowShortLocal then
        fs := fs.push { key := s!"name:{segSafe nc.rel}:{segSafe nc.id}", msg := s!"{nc.rel}:{nc.lineNo}: unresolved Lean name `{nc.id}`" }

  return splitTimeouts fs

/-- Preserve every already observed timeout on every exit, including prerequisite failures. -/
def core (inp : CoreIn) (f : Facts) : IO CoreOut := do
  let out ← evalCore inp f
  let mut ts := out.timeouts
  for t in knownTimeouts inp f do
    if !ts.any (fun x => x.step == t.step) then ts := ts.push t
  return { out with timeouts := ts }

-- s5-smallest-e: `lock` is gone; its cases are the implicit input causes on `Certificate/axioms.lock`.
private def e03Causes : Array String := #[
  "build", "env_audit", "leanchecker", "build_sorry", "sorry", "sorry_decl", "sorry_reached",
  "ax_home", "extra_ax", "reached_ax", "missing_ax", "type", "facts_lock", "vocab", "facts_fail",
  "name_gather", "name"
]

def control : Control := {
  id := "E03"
  family := "edition"
  scope := "unit"
  control := "Axioms: only the admitted 42, homed in Foundations, text as admitted"
  redWhen := "any other axiom or changed text"
  upstream := "axioms.lock"
  release := "all"
  note := "Wrapped v1 prove axioms.lock and foundation audit"
  edges := #[{
    id := "foundations_lock"
    fromPats := #[]
    toPat := "foundations"
    check := "foundations_lock"
    status := .built
    order := 10
    note := "Certificate/axioms.lock matches Lean declared axioms, axiom types, and vocabulary; clean build and leanchecker"
  }]
  routes := #[{
    check := "foundations_lock"
    clean := "testdata/chain/clean"
    plant := "testdata/chain/bad-foundations-lock"
    target := "foundations"
    key := "extra_ax:ExtraAxiom"
    keyPrefix := "extra_ax:"
  }]
  inputs := #["Certificate/axioms.lock", "Certificate/Facts.lean", "Elements.lean", "Elements/Foundations/**"]
  causes := e03Causes
  legacyCauses := e03Causes
}

end V1.Controls.E03

/-! ## Adapter -/

namespace V1.Controls.E03

open V1.Chain
open V1.Controls

def facts (ctx : ChainCtx) : Facts := {
  foundationBuildTimedOut := ctx.foundationBuildTimedOut
  foundationBuildOk := ctx.foundationBuildOk
  foundationBuildLog := ctx.foundationBuildLog
  failedBuildMods := ctx.failedBuildMods
  timedOutMods := ctx.timedOutMods
  lockErr? := ctx.lockErr?
  lockData? := ctx.lockData?
  envAuditTimedOut := ctx.envAuditTimedOut
  envAuditErr? := ctx.envAuditErr?
  envAudit? := ctx.envAudit?
  buildOk := ctx.buildOk
  sorryMods := ctx.sorryMods
  sorryDeclMods := ctx.sorryDeclMods
  nonUnitAuditReachedSorry := ctx.nonUnitAuditReachedSorry
  declaredAxiomMods := ctx.declaredAxiomMods
  factsOutcome := ctx.factsOutcome
  freshFacts? := ctx.freshFacts?
  buildTimedOut := ctx.buildTimedOut
  vocabMap := ctx.vocabMap
  nameGatherErrs := ctx.nameGatherErrs
  nameChecks := ctx.nameChecks
  envNames := ctx.envNames
  kernel := ensureKernelChecked ctx
}

def checks : Array (String × EdgeCheckFn) := #[
  ("foundations_lock", leanGlobalAdapter core facts)
]

end V1.Controls.E03

namespace V1.Chain

def checkFoundationsLock : EdgeCheckFn :=
  V1.Controls.leanGlobalAdapter V1.Controls.E03.core V1.Controls.E03.facts

end V1.Chain
