import V1.Common
import V1.Agree
import V1.Controls.Core
import V1.Controls.Adapt

/-!
# E06: length: Lean lines per Euclid line under the threshold, or a reason the owner accepted

Tier `lean` (unit). Moved verbatim from FIX6C `V1/Chain/Checks.lean` (`evalProofLength`,
`checkProofLength`).

s5-smallest-e (S5 b01 review, astra): the Lean file and the record are read first and fail closed in `core`
(`readTreeInput`), whatever the ratio; a blank `--` line is no Euclid line; an exclusive helper is read as a declared
input (`Elements/**/*.lean`), its path canonical or refused (`read_lemma`), its range inside its file or
`meta_exclusive`. Not decided here: who accepted a `length_reason` (any non-blank reason still passes; no owner
ruling or byte binding is among this control's inputs).

s5-w2-e (S5 wave 2, the r44 reads): a helper module outside `Elements/` is refused (`read_lemma`), never opened; in
E06's own verdict a helper that is absent is `input_missing:<helper>`; a timeout the facts hold stays beside an input
finding. Not decided here either: what counts as a Euclid line (the `--` lines as written; folded A-33's policy
tables are not among the inputs), and proof steps removed (no retained-step baseline).
-/

namespace V1.Controls.E06

open V1.Chain
open V1.Controls

/-! ## Core -/

structure Facts where
  timedOutMods : Std.HashSet String
  failedBuildMods : Std.HashMap String String
  builtModules : Array String
  envAuditTimedOut : Bool
  envAuditErr? : Option String
  propMetaMap : Std.HashMap Nat PropDeclMeta
  exclusiveLemmas : Std.HashMap String (Array ExclusiveLemma)

private def countNonEmptyCodeLines (src : String) : Except String Nat := do
  let sc ← Fidelity.scan src
  let codeStr := String.ofList sc.code.toList
  let codeLines := (codeStr.replace "\r\n" "\n").splitOn "\n"
  let mut cnt := 0
  for cl in codeLines do
    if !(trimStr cl).isEmpty then cnt := cnt + 1
  return cnt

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

/-- The `--` lines that carry Euclid's words. s5-smallest-e (S5 E06 F2): a `--` line with no letter or digit after
    its dashes (a blank `--`, a rule of dashes) carries none and is not counted, so padding the comments cannot lower
    the ratio. -/
private def countEuclidDashLines (body : String) : Except String Nat := do
  let sc ← Fidelity.scan body
  let dashSet := dashCommentLineSet body sc
  let rawLines := ((body.replace "\r\n" "\n").splitOn "\n").toArray
  let codeLines := (((String.ofList sc.code.toList).replace "\r\n" "\n").splitOn "\n").toArray
  let mut cnt := 0
  for idx in [:rawLines.size] do
    let rLn := rawLines[idx]!
    let cLn := if idx < codeLines.size then codeLines[idx]! else ""
    let hasCode := lineCodeHasNonBullet cLn
    if !hasCode && dashSet.contains idx && lineStartsWithDashComment rLn &&
        (stripDashPrefix rLn).toList.any Char.isAlphanum then
      cnt := cnt + 1
  return cnt

/-- E06's verdict findings (`core` reads its two declared inputs first). s5-w2-e (S5 wave 2, E06 hole 2): with
    `inputKeys` (E06's own `core`), a helper module that is absent is the declared input's absence,
    `input_missing:<helper>`; one present but refused (a symlink on its path, a FIFO, empty) stays `read_lemma`, its
    input cause in the message (s5-smallest-e, `fixes/s5-e06-4-test.lean`). Without `inputKeys` (E07, which composes
    this verdict and takes `read_lemma` for a prerequisite) every helper read failure stays `read_lemma`. -/
def evalFindings (inp : CoreIn) (f : Facts) (u : BookIUnit) (inputKeys : Bool := false) : IO (Array Finding) := do
  let nn := pad2 u.num
  let leanRel := s!"Elements/BookI/Prop{nn}.lean"
  let recRel := s!"review/I/{nn}.toml"
  let expectedMod := unitExpectedMod u
  if f.timedOutMods.contains expectedMod then
    return #[{ key := s!"timeout:build:{expectedMod}", msg := s!"timeout: {expectedMod} build exceeded time limit" }]
  if let some modErr := f.failedBuildMods[expectedMod]? then
    return #[{ key := s!"build:{expectedMod}", msg := s!"{expectedMod} build failed: {clipStr (trimStr modErr) 80}" }]
  if !f.builtModules.contains expectedMod then
    return #[{ key := s!"build:{expectedMod}", msg := s!"{expectedMod} did not build" }]
  if f.envAuditTimedOut then
    return #[{ key := "timeout:env_audit", msg := "timeout: chain env probe exceeded time limit" }]
  if let some ae := f.envAuditErr? then
    return #[{ key := "env_audit", msg := ae }]
  let some pm := f.propMetaMap[u.num]?
    | return #[{ key := "meta", msg := s!"{leanRel}: missing probe metadata" }]
  if !pm.exists_ then
    return #[{ key := "missing_prop", msg := s!"{leanRel}: Prop{u.num} missing" }]
  let some exLemmas := f.exclusiveLemmas[u.short]?
    | return #[{ key := "meta_exclusive", msg := s!"{leanRel}: missing exclusive lemma probe data for {u.short}" }]

  let leanTxt ← match ← readBookIRaw inp.tree leanRel with
    | .ok s => pure s
    | .error err => return #[{ key := "read_lean", msg := err }]
  let baseLeanLines ← match countNonEmptyCodeLines leanTxt with
    | .ok n => pure n
    | .error err => return #[{ key := "scan", msg := s!"{leanRel}: {err}" }]
  let body := proofBodyAfterDecl leanTxt pm
  let euclidLines ← match countEuclidDashLines body with
    | .ok n => pure n
    | .error err => return #[{ key := "scan", msg := s!"{leanRel}: {err}" }]

  let mut extCache : Std.HashMap String (Array String) := {}
  let mut extLineSet : Std.HashSet (String × Nat) := {}
  for ex in exLemmas do
    let rawExRel := (ex.module.replace "." "/") ++ ".lean"
    -- s5-smallest-e (S5 E06 F4): a helper path that is not canonical is refused, never opened as given; the helper
    -- module is read as a declared input (`Elements/**/*.lean`): no symlink on its path, no FIFO, never outside.
    let exRel ← match canonTreeRelPath rawExRel with
      | .ok r => pure r
      | .error err => return #[{ key := "read_lemma", msg := s!"{ex.name}: helper module path {rawExRel}: {err}" }]
    if exRel == leanRel then continue
    -- s5-w2-e (S5 wave 2, E06 hole 1): a helper outside the declared `Elements/**/*.lean` is refused, never opened.
    if !exRel.startsWith "Elements/" then
      return #[{ key := "read_lemma", msg := s!"{ex.name}: helper module {ex.module} is not under the declared Elements/**/*.lean" }]
    -- s5-smallest-e (S5 E06 F5): a helper range the probe cannot place (no start line, end before start) is
    -- probe data the count cannot use: fail closed, never skipped.
    if ex.startLine == 0 || ex.endLine < ex.startLine then
      return #[{ key := "meta_exclusive", msg := s!"{exRel}: exclusive lemma {ex.name} has no usable line range ({ex.startLine}-{ex.endLine})" }]
    let codeArr ← match extCache[exRel]? with
      | some a => pure a
      | none =>
        match ← readTreeInput inp.tree exRel (noCR := true) with
        | .error err =>
          return #[if inputKeys && err.key.startsWith "input_missing:" then err
            else { key := "read_lemma", msg := s!"{err.key}: {err.msg}" }]
        | .ok exSrc =>
          match Fidelity.scan exSrc with
          | .error err => return #[{ key := "scan_lemma", msg := s!"{exRel}: {err}" }]
          | .ok exSc =>
            let a := (((String.ofList exSc.code.toList).replace "\r\n" "\n").splitOn "\n").toArray
            extCache := extCache.insert exRel a
            pure a
    -- s5-smallest-e (S5 E06 F5): a range past the end of its file is not clipped to it.
    if ex.endLine > codeArr.size then
      return #[{ key := "meta_exclusive", msg := s!"{exRel}: exclusive lemma {ex.name} ends at line {ex.endLine}, past the file's {codeArr.size} lines" }]
    let stopLn := ex.endLine
    for ln1 in [ex.startLine : stopLn + 1] do
      let idx := ln1 - 1
      if idx < codeArr.size && !(trimStr codeArr[idx]!).isEmpty then
        extLineSet := extLineSet.insert (exRel, ln1)

  let leanLines := baseLeanLines + extLineSet.size
  let overLimit := (euclidLines > 0 && leanLines > 8 * euclidLines) || (euclidLines == 0 && leanLines > 0)
  if !overLimit then return #[]
  let recDoc ← match ← loadRecordToml inp recRel with
    | .ok d => pure d
    | .error fs => return fs
  let hasReason := match valField? recDoc "route" >>= fun rv => valFieldStr? rv "length_reason" with
    | some s => !(trimStr s).isEmpty
    | none => false
  if hasReason then return #[]
  return #[{
    key := s!"length:{u.short}"
    msg := s!"{leanRel}: {leanLines} Lean lines (+{extLineSet.size} exclusive lemma) / {euclidLines} Euclid lines (> 8x) with no [route].length_reason in {recRel}"
  }]

/-- s5-smallest-e (S5 E06 F3): the two declared inputs are read first and fail closed, whatever the ratio: before,
    the record was read only over the limit, so an under-limit unit stayed green with its record deleted, emptied or
    corrupt. A record that does not parse is `input_malformed`, one that parses to nothing `input_empty`. Kept out of
    `evalFindings`, which E07 reads for the verdict of this check. -/
def core (inp : CoreIn) (f : Facts) (u : BookIUnit) : IO CoreOut := do
  let nn := pad2 u.num
  let leanRel := s!"Elements/BookI/Prop{nn}.lean"
  let recRel := s!"review/I/{nn}.toml"
  let mut errs : Array Finding := #[]
  if let .error e ← readTreeInput inp.tree leanRel (noCR := true) then errs := errs.push e
  match ← readTreeInput inp.tree recRel with
  | .error e => errs := errs.push e
  | .ok txt =>
    match parseTomlStr txt with
    | .error err => errs := errs.push (inputMalformed recRel s!"{recRel}: {err}")
    | .ok d =>
      if ((valDict? d).getD #[]).isEmpty then errs := errs.push (inputEmpty recRel s!"{recRel}: no table or key")
  -- s5-w2-e (S5 wave 2, E06 hole 3): a timeout the facts hold (the unit's build, the env probe) stays beside an
  -- input finding: the missing input is red, and the known timeout is not lost with it.
  if !errs.isEmpty then
    let expectedMod := unitExpectedMod u
    let mut ts : Array StepTimeout := #[]
    if f.timedOutMods.contains expectedMod then
      ts := ts.push { step := "build", msg := s!"timeout: {expectedMod} build exceeded time limit" }
    if f.envAuditTimedOut then
      ts := ts.push { step := "env_audit", msg := "timeout: chain env probe exceeded time limit" }
    return { findings := errs, timeouts := ts }
  let fs ← evalFindings inp f u (inputKeys := true)
  let out := CoreOut.ofLegacy (fs.filter (·.key.startsWith "timeout:"))
  let mut ts := out.timeouts
  if f.envAuditTimedOut && !ts.any (·.step == "env_audit") then
    ts := ts.push { step := "env_audit", msg := "timeout: chain env probe exceeded time limit" }
  return { findings := fs.filter (fun x => !x.key.startsWith "timeout:"), timeouts := ts }

private def e06Causes : Array String := #[
  "build", "env_audit", "meta", "missing_prop", "meta_exclusive", "read_lean",
  "scan", "read_lemma", "scan_lemma", "read_rec", "toml", "length"
]

def control : Control := {
  id := "E06"
  family := "edition"
  scope := "unit"
  control := "Length: Lean lines per Euclid line under the threshold, or a reason the owner accepted"
  redWhen := "over it with no accepted reason"
  upstream := "E01"
  release := "v1"
  note := "Round 7 addendum: 8x Lean-to-Euclid line ratio unless [route].length_reason"
  edges := #[{
    id := "proof_length"
    fromPats := #["proof:u"]
    toPat := "record:u"
    check := "proof_length"
    status := .built
    order := 130
    note := "E06: Lean lines per -- Euclid line <= 8 unless [route].length_reason is set in review/I/NN.toml"
  }]
  routes := #[{
    check := "proof_length"
    clean := "testdata/chain/clean"
    plant := "testdata/chain/bad-proof-length"
    target := "record:I.1"
    key := "length:I.1"
    keyPrefix := "length:"
  }]
  inputs := #["Elements/BookI/PropNN.lean", "review/I/NN.toml", "Elements/**/*.lean"]
  causes := e06Causes
  legacyCauses := e06Causes
}

end V1.Controls.E06

/-! ## Adapter -/

namespace V1.Controls.E06

open V1.Chain
open V1.Controls

def facts (ctx : ChainCtx) (_u : BookIUnit) : Facts := {
  timedOutMods := ctx.timedOutMods
  failedBuildMods := ctx.failedBuildMods
  builtModules := ctx.builtModules
  envAuditTimedOut := ctx.envAuditTimedOut
  envAuditErr? := ctx.envAuditErr?
  propMetaMap := ctx.propMetaMap
  exclusiveLemmas := ctx.exclusiveLemmas
}

def checks : Array (String × EdgeCheckFn) := #[
  ("proof_length", leanUnitAdapter core facts)
]

end V1.Controls.E06

namespace V1.Chain

def evalProofLength (ctx : ChainCtx) (u : BookIUnit) : IO (Array Finding) :=
  V1.Controls.E06.evalFindings (V1.Controls.CoreIn.ofCtx ctx) (V1.Controls.E06.facts ctx u) u

def checkProofLength : EdgeCheckFn :=
  V1.Controls.leanUnitAdapter V1.Controls.E06.core V1.Controls.E06.facts

end V1.Chain
