import V1.Common
import V1.Prove
import V1.Controls.Core
import V1.Controls.Adapt

/-!
# X01: companions and the frozen set of Book I entries

Tier `lean` (global). Adapted from FIX6C `V1/Chain/Checks.lean` (`checkCompanions`); S5 (reviews F2, F3 and
cross-cutting guards) added `readInput` on both declared inputs (`Elements/Companions.lean` and
`Certificate/ReleaseI.lean`, reporting `input_missing`/`input_unreadable`/`input_empty` and refusing symlinks and
FIFOs), `protocol:*` failure checks when ReleaseI reports protocol errors, evaluates zero L2 entries, or exits nonzero
without structured findings, and `splitTimeouts` so timeouts are carried in `CoreOut.timeouts` beside findings. Review
F1 is open: no approved inventory or A-01 receipt is read, so "the frozen set" is ReleaseI's L2 check of the
candidate, not a comparison with an approved unit/name/role/type-digest set.
-/

namespace V1.Controls.X01

open V1.Chain
open V1.Controls

/-! ## Core -/

structure Facts where
  buildTimedOut : Bool
  timedOutMods : Std.HashSet String
  failedBuildMods : Std.HashMap String String
  builtModules : Array String
  envAuditTimedOut : Bool
  envAuditErr? : Option String
  releaseTimedOut : Bool
  releaseReport : ReleaseIReport
  companionsInfo : CompanionCheckInfo
  sorryMods : Std.HashSet String
  sorryDeclMods : Array (String × String)
  declaredAxiomMods : Std.HashMap String String

/-- Resolve the supplied root, then refuse links and special files below it before reading
    (S5 cross-cutting input guard: missing -> `input_missing`, symlink/FIFO/non-regular/non-UTF-8 ->
    `input_unreadable`, zero-byte -> `input_empty`). -/
private def readInput (inp : CoreIn) (rel : String) : IO (Except Finding String) := do
  try
    let mut p ← IO.FS.realPath inp.tree
    let parts := (rel.splitOn "/").toArray
    for i in [:parts.size] do
      p := p / parts[i]!
      let m ← try p.symlinkMetadata catch e =>
        if (match e with | .noFileOrDirectory .. => true | _ => false) then
          return .error (inputMissing rel s!"missing {rel}")
        return .error (inputUnreadable rel s!"{rel}: cannot inspect path")
      if m.type == .symlink || (i + 1 < parts.size && m.type != .dir) ||
          (i + 1 == parts.size && m.type != .file) then
        return .error (inputUnreadable rel s!"{rel}: symlink or nonregular input")
    match ← readUtf8File p with
    | .error e => return .error (inputUnreadable rel s!"{rel}: {e}")
    | .ok txt =>
      if txt.isEmpty then return .error (inputEmpty rel s!"{rel}: empty input")
      return .ok txt
  catch e =>
    if (match e with | .noFileOrDirectory .. => true | _ => false) then
      return .error (inputMissing rel s!"missing {rel}")
    return .error (inputUnreadable rel s!"{rel}: cannot inspect root")

/-- S5 timeout separation (BUILD-RULES 6): carry `timeout:<step>` entries in `CoreOut.timeouts`
    beside independent findings, never inside `findings`. -/
private def splitTimeouts (fs : Array Finding) : CoreOut :=
  let isTimeout := fun (f : Finding) => f.key.startsWith "timeout:"
  {
    findings := fs.filter (!isTimeout ·)
    timeouts := (CoreOut.ofLegacy (fs.filter isTimeout)).timeouts
  }

def core (inp : CoreIn) (f : Facts) : IO CoreOut := do
  let mut fs : Array Finding := #[]
  -- S5 review X01 F3 and cross-cutting input guard: check both declared inputs fail closed
  for rel in #["Elements/Companions.lean", "Certificate/ReleaseI.lean"] do
    match ← readInput inp rel with
    | .error err => fs := fs.push err
    | .ok _ => pure ()
  if f.buildTimedOut || f.timedOutMods.contains "Elements.Companions" then
    return splitTimeouts (fs.push { key := "timeout:build:Elements.Companions", msg := "timeout: Elements.Companions build exceeded time limit" })
  if let some err := f.failedBuildMods["Elements.Companions"]? then
    return CoreOut.ofFindings (fs.push { key := "build:Elements.Companions", msg := s!"Elements.Companions build failed: {clipStr (trimStr err) 80}" })
  if !f.builtModules.contains "Elements.Companions" then
    return CoreOut.ofFindings (fs.push { key := "build:Elements.Companions", msg := "Elements.Companions did not build" })
  if f.envAuditTimedOut then
    return splitTimeouts (fs.push { key := "timeout:env_audit", msg := "timeout: chain env probe exceeded time limit" })
  if let some ae := f.envAuditErr? then
    return CoreOut.ofFindings (fs.push { key := "env_audit", msg := ae })
  if f.releaseTimedOut || f.releaseReport.timedOut then
    return splitTimeouts (fs.push { key := "timeout:release_i", msg := "timeout: ReleaseI exceeded time limit" })
  -- S5 review X01 F2: fail closed on ReleaseI protocol errors, zero L2 entries checked, or failed exit without findings
  -- (r74 review F2: one key for them all; a diagnostic may hold a count, so it stays in `msg`, never in the key)
  for err in f.releaseReport.protocolErrs do
    fs := fs.push { key := "protocol:report", msg := err }
  let l2? := f.releaseReport.summaries["L2"]?
  if !(l2?.any (fun row => row.green + row.red > 0)) then
    fs := fs.push { key := "protocol:coverage", msg := "ReleaseI must check a nonempty L2 inventory" }
  if !f.releaseReport.exitZero && f.releaseReport.protocolErrs.isEmpty &&
      f.releaseReport.globalFails.isEmpty && f.releaseReport.unitFails.isEmpty then
    fs := fs.push { key := "protocol:release", msg := "ReleaseI failed without structured findings" }
  if !f.companionsInfo.walked then
    fs := fs.push { key := "companions_unwalked", msg := "Elements.companions list was not evaluated by probe" }
  if f.sorryMods.contains "Elements.Companions" then
    fs := fs.push { key := "sorry:Elements.Companions", msg := "sorry detected in Elements.Companions" }
  for (declName, dm) in f.sorryDeclMods do
    if dm == "Elements.Companions" then
      fs := fs.push { key := s!"sorry_decl:{declName}", msg := s!"sorry detected in {declName} ({dm})" }
  for (axName, mod) in f.declaredAxiomMods.toList do
    if mod == "Elements.Companions" then
      fs := fs.push { key := s!"decl_ax:{axName}", msg := s!"axiom {axName} declared in Elements.Companions" }
  for err in f.companionsInfo.errs do
    fs := fs.push { key := s!"comp:{err}", msg := err }
  for gf in f.releaseReport.globalFails do
    if gf.cond == "L2" then
      fs := fs.push { key := s!"l2:{gf.ref}", msg := gf.msg }
  for (_, ufs) in f.releaseReport.unitFails.toList do
    for uf in ufs do
      if uf.cond == "L2" then
        fs := fs.push { key := s!"l2:{uf.ref}", msg := uf.msg }
  return splitTimeouts fs

-- S5 review X01 F3: `missing_file` is gone (an absent Elements/Companions.lean is `input_missing`, an implicit cause).
private def x01Causes : Array String := #[
  "build", "env_audit", "companions_unwalked",
  "sorry", "sorry_decl", "decl_ax", "comp", "l2"
]

def control : Control := {
  id := "X01"
  family := "edition"
  scope := "book"
  control := "Companions and the frozen set of Book I entries"
  redWhen := "an entry added or gone unapproved"
  upstream := "approval"
  release := "v1"
  note := "Companions declaration and ReleaseI L2 frozen-entry check"
  edges := #[{
    id := "companions_check"
    fromPats := #["foundations"]
    toPat := "companions"
    check := "companions_check"
    status := .built
    order := 260
    note := "Elements/Companions.lean lists declared non-porism theorems in their proposition namespaces"
  }]
  routes := #[{
    check := "companions_check"
    clean := "testdata/chain/clean"
    plant := "testdata/chain/bad-companions"
    target := "companions"
    key := "comp:companion Elements.BookI.Prop1.ghost is not declared"
    keyPrefix := "comp:"
  }]
  inputs := #["Elements/Companions.lean", "Certificate/ReleaseI.lean"]
  causes := x01Causes.push "protocol"
  legacyCauses := x01Causes
}

end V1.Controls.X01

/-! ## Adapter -/

namespace V1.Controls.X01

open V1.Chain
open V1.Controls

def facts (ctx : ChainCtx) : Facts := {
  buildTimedOut := ctx.buildTimedOut
  timedOutMods := ctx.timedOutMods
  failedBuildMods := ctx.failedBuildMods
  builtModules := ctx.builtModules
  envAuditTimedOut := ctx.envAuditTimedOut
  envAuditErr? := ctx.envAuditErr?
  releaseTimedOut := ctx.releaseTimedOut
  releaseReport := ctx.releaseReport
  companionsInfo := ctx.companionsInfo
  sorryMods := ctx.sorryMods
  sorryDeclMods := ctx.sorryDeclMods
  declaredAxiomMods := ctx.declaredAxiomMods
}

def checks : Array (String × EdgeCheckFn) := #[
  ("companions_check", leanGlobalAdapter core facts)
]

end V1.Controls.X01

namespace V1.Chain

def checkCompanions : EdgeCheckFn :=
  V1.Controls.leanGlobalAdapter V1.Controls.X01.core V1.Controls.X01.facts

end V1.Chain
