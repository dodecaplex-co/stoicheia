import V1.Common
import V1.Prove
import V1.Controls.Core
import V1.Controls.Adapt

/-!
# E02: statement as approved and frozen

Tier `lean` (unit). Moved verbatim from FIX6C `V1/Chain/Checks.lean` (`checkProveReleaseI`); since changed by s5-w2
(E02 F3-F5): malformed fresh facts are not ready, absent or unreadable declared inputs carry their `input_*` cause, and
timeouts are carried beside the findings.
-/

namespace V1.Controls.E02

open V1.Chain
open V1.Controls

/-! ## Core -/

/-- Keep the legacy unit anchor; other entry identities use a tagged hash of the reference alone. -/
private def entryAnchor (ref : String) : String :=
  if isUnitId ref then ref else hashAnchor ref

structure Facts where
  timedOutMods : Std.HashSet String
  failedBuildMods : Std.HashMap String String
  buildTimedOut : Bool
  buildOk : Bool
  releaseTimedOut : Bool
  releaseReport : ReleaseIReport
  bookIEntries : Array String
  freshByRef : Std.HashMap String Base.Value
  frozenBinders? : Option FrozenBindersData
  frozenBindersErr? : Option String
  envAuditTimedOut : Bool
  envAuditErr? : Option String
  factsOutcome : StepOutcome
  freshFacts? : Option Base.Value
  frozenStmtBinders : Std.HashMap String String
  factsNameByRef : Std.HashMap String String
  /-- s5-w2 (E02 F3): the fresh facts' duplicate refs and malformed proposition rows (`parseFactsPropositions`). -/
  freshFactsDupRefs : Array String
  freshFactsBadEntries : Nat

/-- A declared source: absent is `input_missing`; links, special files and unreadable or non-UTF-8 bytes are
    `input_unreadable`; blank text is `input_empty`. `none` only for readable, nonempty text. -/
private def declaredInput (inp : CoreIn) (rel : String) : IO (Option Finding) := do
  -- The selected tree root may be an alias; no component below it may be a link.
  let mut dir := inp.tree
  for part in (rel.splitOn "/").dropLast do
    dir := dir / part
    let kind ← try pure (← dir.symlinkMetadata).type catch e =>
      match e with
      | .noFileOrDirectory .. => return some (inputMissing rel s!"missing {rel}")
      | _ => return some (inputUnreadable rel s!"{rel}: {e}")
    if kind != .dir then return some (inputUnreadable rel s!"{rel}: non-directory or symlink ancestor")
  let kind? ← try pure (some (← (inp.tree / rel).symlinkMetadata).type) catch e =>
    match e with
    | .noFileOrDirectory .. => return some (inputMissing rel s!"missing {rel}")
    | _ => return some (inputUnreadable rel s!"{rel}: {e}")
  match kind? with
  | some .file =>
    match ← inp.readDeclared rel with
    | .error f => return some f
    | .ok s =>
      if (trimStr s).isEmpty then return some (inputEmpty rel s!"empty {rel}")
      return none
  | _ => return some (inputUnreadable rel s!"{rel}: symlink or special file")

/-- s5-w2 (E02 F4): the frozen binder approval map (`--binders`, the checker installation's
    `chain/RELEASE-I-BINDERS.toml`, or a fixture's own map) by its input cause, from the error `parseFrozenBindersToml`
    or `resolveFrozenBindersPath` gave: absent is `input_missing:--binders`, unreadable bytes `input_unreadable`,
    empty text `input_empty`, anything else `input_malformed`. -/
private def bindersInput (err? : Option String) : Finding :=
  let anchor := "--binders"
  match err? with
  | none => inputMissing anchor "missing frozen binder approval map"
  | some e =>
    if e.startsWith "missing frozen binder" then inputMissing anchor s!"frozen binder approval map: {e}"
    else if e.startsWith "empty frozen binder" then
      inputEmpty anchor s!"frozen binder approval map: {e}"
    else if e.startsWith "cannot read " || e.startsWith "invalid UTF-8: " then
      inputUnreadable anchor s!"frozen binder approval map: {e}"
    else inputMalformed anchor s!"frozen binder approval map: {e}"

/-- Validate the fields consumed from fresh facts before any filtering or reference lookup.
    An omitted attachment list means no attachments; a present list must contain distinct, nonempty references. -/
private def freshFactsInput (f : Facts) : Option Finding := Id.run do
  let anchor := "Certificate/Facts.lean"
  if !f.factsOutcome.isPass then
    if let .fail msg := f.factsOutcome then
      if msg.startsWith "input_missing:" then return some (inputMissing anchor msg)
      if msg.startsWith "input_unreadable:" then return some (inputUnreadable anchor msg)
      if msg.startsWith "input_empty:" then return some (inputEmpty anchor msg)
      if msg.startsWith "input_malformed:" then return some (inputMalformed anchor msg)
    return none
  let bad := inputMalformed anchor "malformed output of Certificate/Facts.lean"
  if f.freshFactsBadEntries > 0 || !f.freshFactsDupRefs.isEmpty then return some bad
  let some doc := f.freshFacts?
    | return some (inputMissing anchor "Certificate/Facts.lean produced no facts document")
  let some rows := valField? doc "propositions" >>= valList? | return some bad
  if rows.isEmpty then return some (inputEmpty anchor "facts contain no proposition rows")
  let mut seen : Std.HashSet String := {}
  for row in rows do
    let some ref := valFieldStr? row "ref" | return some bad
    let some name := valFieldStr? row "name" | return some bad
    if (trimStr ref).isEmpty || ref != trimStr ref ||
        (trimStr name).isEmpty || name != trimStr name || seen.contains ref then return some bad
    seen := seen.insert ref
    if let some value := valField? row "attached" then
      let some attached := valList? value | return some bad
      let mut refs : Std.HashSet String := {}
      for value in attached do
        let some ar := valStr? value | return some bad
        if (trimStr ar).isEmpty || ar != trimStr ar || refs.contains ar then return some bad
        refs := refs.insert ar
  return none

private def coreChecked (inp : CoreIn) (f : Facts) (u : BookIUnit) : IO CoreOut := do
  let expectedMod := unitExpectedMod u
  let mut fs : Array Finding := #[]
  -- s5-w2 (E02 F5): a timeout is its own outcome, carried beside the findings, never one of them.
  let mut tos : Array StepTimeout := #[]
  -- Validate every declared source and the selected approval map independently of step failures.
  for rel in #["Certificate/ReleaseI.lean", "Certificate/Facts.lean",
      s!"Elements/BookI/Prop{pad2 u.num}.lean"] do
    if let some err ← declaredInput inp rel then fs := fs.push err
  if f.frozenBinders?.isNone then
    fs := fs.push (bindersInput f.frozenBindersErr?)
    fs := fs.push
      { key := "protocol:frozen_binders",
        msg := f.frozenBindersErr?.getD "missing frozen binder approval map" }
  if !fs.isEmpty then return CoreOut.ofFindings fs
  if f.timedOutMods.contains expectedMod then
    return CoreOut.ofTimeout "build" s!"timeout: {expectedMod} build exceeded time limit"
  if let some modErr := f.failedBuildMods[expectedMod]? then
    fs := fs.push { key := s!"build:{expectedMod}", msg := s!"{expectedMod} build failed: {clipStr (trimStr modErr) 80}" }
    return CoreOut.ofLegacy fs
  if f.buildTimedOut then
    return CoreOut.ofTimeout "build" "timeout: lake build exceeded time limit"
  if !f.buildOk then
    return CoreOut.ofFindings #[{ key := "blocked:release_i", msg := "Certificate/ReleaseI.lean unrun because another module failed to build" }]
  if f.releaseTimedOut || f.releaseReport.timedOut then
    return CoreOut.ofTimeout "release_i" "timeout: Certificate/ReleaseI.lean exceeded time limit"
  -- Generated facts defects do not block independent ReleaseI or binder findings.
  let freshErr? := freshFactsInput f
  if let some err := freshErr? then
    fs := fs.push err
    fs := fs.push { key := "facts_fail", msg := err.msg }

  if !f.releaseReport.protocolErrs.isEmpty then
    fs := fs.push
      { key := "protocol:release_i",
        msg := String.intercalate "\n" f.releaseReport.protocolErrs.toList }
  for gf in f.releaseReport.globalFails do
    if gf.cond != "L9" then
      fs := fs.push { key := s!"global:{gf.cond}:{entryAnchor gf.ref}", msg := gf.msg }
  let uFails := f.releaseReport.unitFails.getD u.short #[]
  let mut failedL2Entries : Std.HashSet String := {}
  for uf in uFails do
    if uf.cond == "L2" || uf.cond == "L7" || uf.cond == "L8" || uf.cond == "protocol" then
      if uf.cond == "L2" then failedL2Entries := failedL2Entries.insert uf.ref
      fs := fs.push { key := s!"unit:{uf.cond}:{entryAnchor uf.ref}", msg := uf.msg }

  let mut unitEntries : Array String := #[u.short]
  for er in f.bookIEntries do
    if (er.splitOn " ").headD er == u.short && !unitEntries.contains er then
      unitEntries := unitEntries.push er
  if freshErr?.isNone then
    if let some ent := f.freshByRef[u.short]? then
      for ar in (valField? ent "attached" >>= valList?).getD #[] |>.filterMap valStr? do
        if !unitEntries.contains ar then unitEntries := unitEntries.push ar
  if let some fb := f.frozenBinders? then
    for er in fb.order do
      if (er.splitOn " ").headD er == u.short && !unitEntries.contains er then
        unitEntries := unitEntries.push er

  for eRef in unitEntries do
    match f.releaseReport.entryCondVerdicts[eRef]? with
    | none =>
      if !failedL2Entries.contains eRef then
        fs := fs.push { key := s!"protocol:missing_verdicts:{entryAnchor eRef}", msg := s!"ReleaseI missing verdicts for entry '{eRef}'" }
    | some conds =>
      if conds.getD "L2" false == false && !failedL2Entries.contains eRef then
        fs := fs.push { key := s!"unit:L2:{entryAnchor eRef}", msg := s!"ReleaseI missing or failing L2 verdict for entry '{eRef}'" }
      if conds.getD "L2" false == true then
        for c in #["L3", "L4", "L5", "L6", "L7", "L8", "L9"] do
          if !conds.contains c then
            fs := fs.push { key := s!"protocol:missing_{c}:{entryAnchor eRef}", msg := s!"ReleaseI missing {c} verdict for entry '{eRef}'" }

  -- R571 / R577: enforce frozen statement binder/hypothesis names from v1's owned approval map
  if f.envAuditTimedOut then
    tos := tos.push { step := "env_audit", msg := "timeout: chain env probe exceeded time limit" }
  else if let some ae := f.envAuditErr? then
    fs := fs.push { key := "env_audit", msg := ae }
  else
    match f.frozenBinders?, f.frozenBindersErr? with
    | none, some fbe =>
      -- s5-w2 (E02 F4): the input cause first; `protocol:frozen_binders` stays beside it (Tests.lean pins it).
      fs := fs.push (bindersInput (some fbe))
      fs := fs.push { key := "protocol:frozen_binders", msg := s!"frozen binder approval map error: {fbe}" }
    | none, none =>
      fs := fs.push (bindersInput none)
      fs := fs.push { key := "protocol:frozen_binders", msg := "missing frozen binder approval map" }
    | some fb, _ =>
      -- Hole 5: fresh, successfully read facts are an explicit prerequisite of the facts-disagreement
      -- check; propagate facts timeout as unchecked (without erasing any binder failure) and fail closed
      -- on other absent/malformed facts.
      let mut factsReady := false
      match f.factsOutcome, f.freshFacts? with
      | .pass, some _ =>
        match freshErr? with
        | none => factsReady := true
        | some err =>
          -- A parsed empty array still proves that required reference/name mappings are missing.
          -- Empty output bytes have a .fail outcome and never reach this arm.
          if err.key == "input_empty:Certificate/Facts.lean" then
            factsReady := true
      | .timeout step msg, _ =>
        tos := tos.push { step, msg }
      | .fail msg, _ =>
        if freshErr?.isNone then
          -- s5-w2 (E02 F4): retain the input cause, without duplicating a reported facts failure.
          match ← declaredInput inp "Certificate/Facts.lean" with
          | some ff => fs := fs.push ff
          | none => fs := fs.push { key := "facts_fail", msg := s!"fresh facts unavailable for binder agreement check: {msg}" }
      | .pass, none =>
        if freshErr?.isNone then
          fs := fs.push { key := "facts_fail", msg := "fresh facts unavailable for binder agreement check" }
      for iss in validateFrozenBinders fb unitEntries f.frozenStmtBinders f.factsNameByRef factsReady do
        let l7Key := s!"unit:L7:{entryAnchor iss.ref}"
        if !failedL2Entries.contains iss.ref && !fs.any (fun f => f.key == l7Key) then
          fs := fs.push { key := l7Key, msg := iss.msg }

  if fs.isEmpty && tos.isEmpty && !f.releaseReport.exitZero &&
      f.releaseReport.globalFails.isEmpty && f.releaseReport.unitFails.isEmpty then
    fs := fs.push { key := "release_i", msg := "Certificate/ReleaseI.lean exited non-zero without structured findings" }
  -- s5-w2 (E02 F5): findings and timeouts apart (the adapter still lists a timeout beside a red, as the chain reads it).
  return { findings := fs, timeouts := tos }

/-- Preserve independently recorded timeouts even when a prerequisite returns early.
    The producer marks unrun release/audit steps timed out after a build timeout; those remain one build timeout. -/
def core (inp : CoreIn) (f : Facts) (u : BookIUnit) : IO CoreOut := do
  let mut out ← coreChecked inp f u
  let keep := fun (o : CoreOut) (step msg : String) =>
    if o.timeouts.any (fun t => t.step == step) then o else o ++ CoreOut.ofTimeout step msg
  if f.buildTimedOut || f.timedOutMods.contains (unitExpectedMod u) then
    out := keep out "build" "timeout: build exceeded time limit"
  if f.releaseTimedOut || (f.releaseReport.timedOut && !f.buildTimedOut) then
    out := keep out "release_i" "timeout: Certificate/ReleaseI.lean exceeded time limit"
  if f.envAuditTimedOut && !f.buildTimedOut then
    out := keep out "env_audit" "timeout: chain env probe exceeded time limit"
  if let .timeout step msg := f.factsOutcome then out := keep out step msg
  return out

private def e02Causes : Array String := #[
  "build", "blocked", "protocol", "global", "unit", "env_audit", "facts_fail", "release_i"
]

def control : Control := {
  id := "E02"
  family := "edition"
  scope := "unit"
  control := "Statement as approved and frozen"
  redWhen := "a statement prints other than the frozen one"
  upstream := "approval"
  release := "all"
  -- R603.14's fold table, bound by X10 `registryCoverage` (lane relfolds, gofaster8; RELGATE X20): A-03, admitted
  -- definitions keep their bodies, and C-110, no statement or definition changes unapproved. Certificate/ReleaseI.lean's
  -- L7 (each Book I statement prints as at the frozen tree) and L8 (each word a statement reaches prints its kind and
  -- type, and a definition's value, as at the frozen tree; a word not in the frozen vocabulary is RED) reach `core` as
  -- `unit:L7:<ref>` and `unit:L8:<ref>`: a changed statement, a reached definition's changed body, a primitive's
  -- changed kind (an opaque made a definition), a definition merged into another, or a new word is refused when
  -- Certificate/ReleaseI.lean reports it. Those L2-L9 verdicts are that program's, and it is part of the judged tree.
  -- E02's own check, independent of it, is narrower: each entry's binder signature (read by v1's own probe) and its
  -- facts name against v1's approval map (`validateFrozenBinders`). So a ReleaseI.lean that reports GREEN for a changed
  -- statement with the same binders (`True` made `True ∧ True`) passes here, and A-03/C-110's exact authorization
  -- against an admitted declaration inventory is not read: both open (s5-w2 E02 F1, F2; they need a trusted statement
  -- baseline and inventory that no input of this control holds). An axiom's
  -- change (a definition made an axiom among them) is E03's: `extra_ax`, `missing_ax`, `type`. B-10 (the change list
  -- put to the owner before landing) and C-10 (the recovered approved rosters), folded into E02 and E03, are not
  -- claimed: neither control reads them.
  folds := #["A-03", "C-110"]
  note := "Wrapped v1 prove Certificate/ReleaseI.lean L2-L9 check"
  edges := #[{
    id := "prove_release_i"
    fromPats := #["foundations", "companions"]
    toPat := "statement:u"
    check := "prove_release_i"
    status := .built
    order := 50
    note := "Certificate/ReleaseI.lean L2 to L9"
  }]
  routes := #[{
    check := "prove_release_i"
    clean := "testdata/chain/clean"
    plant := "testdata/chain/bad-prove-release-i"
    target := "statement:I.1"
    key := "unit:L7:I.1"
    keyPrefix := "unit:L7:"
  }]
  inputs := #["Certificate/ReleaseI.lean", "Certificate/Facts.lean", "Elements/BookI/PropNN.lean", "--binders"]
  causes := e02Causes
  legacyCauses := e02Causes
}

end V1.Controls.E02

/-! ## Adapter -/

namespace V1.Controls.E02

open V1.Chain
open V1.Controls

def facts (ctx : ChainCtx) (_u : BookIUnit) : Facts := {
  timedOutMods := ctx.timedOutMods
  failedBuildMods := ctx.failedBuildMods
  buildTimedOut := ctx.buildTimedOut
  buildOk := ctx.buildOk
  releaseTimedOut := ctx.releaseTimedOut
  releaseReport := ctx.releaseReport
  bookIEntries := ctx.bookIEntries
  freshByRef := ctx.freshByRef
  frozenBinders? := ctx.frozenBinders?
  frozenBindersErr? := ctx.frozenBindersErr?
  envAuditTimedOut := ctx.envAuditTimedOut
  envAuditErr? := ctx.envAuditErr?
  factsOutcome := ctx.factsOutcome
  freshFacts? := ctx.freshFacts?
  frozenStmtBinders := ctx.frozenStmtBinders
  factsNameByRef := ctx.factsNameByRef
  freshFactsDupRefs := ctx.freshFactsDupRefs
  freshFactsBadEntries := ctx.freshFactsBadEntries
}

def checks : Array (String × EdgeCheckFn) := #[
  ("prove_release_i", leanUnitAdapter core facts)
]

end V1.Controls.E02

namespace V1.Chain

def checkProveReleaseI : EdgeCheckFn :=
  V1.Controls.leanUnitAdapter V1.Controls.E02.core V1.Controls.E02.facts

end V1.Chain
