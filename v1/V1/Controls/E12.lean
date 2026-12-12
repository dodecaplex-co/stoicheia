import V1.Common
import V1.Agree
import V1.Controls.Core
import V1.Controls.Adapt

/-!
# E12: record unused names really unused

Tier `lean` (unit). Moved verbatim from FIX6C `V1/Chain/Checks.lean` (`checkRecordUnused`).

s5-smallest-e (S5 b01 review, astra): the Lean file and the record are read first and fail closed (`readTreeInput`);
the record's claims are read strictly (`unusedClaims`: a wrong-typed `passage` or `unused`, or a listed name with no
`at`, is `input_malformed`). Not decided here: a claim deleted from a record that also holds a true one (the shorter
record is a valid record; no inventory of required claims is among this control's inputs).

s5-w2-e (S5 wave 2, the r44 reads): an `unused` that lists no name, or holds a blank one, is `input_malformed` too; a
key segment taken from an `at` or a name is hashed when it would be empty or `E12` (`segSafe`); a timeout the facts
hold stays beside an input finding. A record with no `unused` at all still claims nothing and passes. The reads of
the shared context producer (Lean comments, before the core) are not this file's.
-/

namespace V1.Controls.E12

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
  propElabMap : Std.HashMap Nat PropElabInfo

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

/-- s5-smallest-e (S5 E12 F1, F4): the record's unused claims, read strictly. `passage`, when present, is a list of
    tables; a passage's `unused`, when present, a list of strings; a passage that lists a name has a non-blank string
    `at`. Anything else is the record's malformation, never "nothing to check". Returns each claim `(at, names)`. -/
private def unusedClaims (recRel : String) (recDoc : Base.Value) : Except Finding (Array (String × Array String)) := do
  let bad := fun (why : String) => inputMalformed recRel s!"{recRel}: {why}"
  let some pv := valField? recDoc "passage" | return #[]
  let some passages := valList? pv | throw (bad "'passage' is not an array of tables")
  let mut out : Array (String × Array String) := #[]
  let mut idx := 0
  for pVal in passages do
    idx := idx + 1
    if (valDict? pVal).isNone then throw (bad s!"passage #{idx} is not a table")
    let some uv := valField? pVal "unused" | continue
    let some xs := valList? uv | throw (bad s!"passage #{idx}: 'unused' is not a list")
    let some names := xs.mapM valStr? | throw (bad s!"passage #{idx}: 'unused' holds a non-string")
    -- s5-w2-e (S5 wave 2, E12 hole 1): an `unused` that lists nothing claims nothing (a check of zero names is
    -- no check), and a blank name names no binder: both are the record's malformation.
    if names.isEmpty then throw (bad s!"passage #{idx}: 'unused' lists no name")
    if names.any (fun n => (trimStr n).isEmpty) then throw (bad s!"passage #{idx}: 'unused' holds a blank name")
    let atStr := (valFieldStr? pVal "at").getD ""
    if (trimStr atStr).isEmpty then throw (bad s!"passage #{idx} lists unused names with no 'at'")
    out := out.push (atStr, names)
  return out

/-- s5-w2-e (S5 wave 2, E12 hole 2): a record-derived key segment (an `at` selector, a listed name) is its tagged hash
    when it is empty or holds an empty colon segment or one equal to the control id `E12`; an ordinary one is itself
    (the route's `unused:hUnused:Carry a construction cleanly.` is unchanged). -/
private def segSafe (s : String) : String :=
  if s.isEmpty || (s.splitOn ":").any (fun seg => seg.isEmpty || seg == "E12") then hashAnchor s else s

def core (inp : CoreIn) (f : Facts) (u : BookIUnit) : IO CoreOut := do
  -- s5-smallest-e (S5 E12 F3, F5): both declared inputs first, fail closed (`readTreeInput`): absent, a symlink on
  -- the path, a FIFO, empty, or (the record) not TOML or empty TOML are `input_*` on their path.
  let nn := pad2 u.num
  let leanRel := s!"Elements/BookI/Prop{nn}.lean"
  let recRel := s!"review/I/{nn}.toml"
  let mut errs : Array Finding := #[]
  if let .error e ← readTreeInput inp.tree leanRel (noCR := true) then errs := errs.push e
  let mut recDoc? : Option Base.Value := none
  match ← readTreeInput inp.tree recRel with
  | .error e => errs := errs.push e
  | .ok txt =>
    match parseTomlStr txt with
    | .error err => errs := errs.push (inputMalformed recRel s!"{recRel}: {err}")
    | .ok d =>
      if ((valDict? d).getD #[]).isEmpty then errs := errs.push (inputEmpty recRel s!"{recRel}: no table or key")
      else recDoc? := some d
  -- s5-w2-e (S5 wave 2, E12 hole 3): a timeout the facts hold (the unit's build, the env probe) stays beside an input
  -- finding: the missing input is red, and the known timeout is not lost with it.
  let expectedMod := unitExpectedMod u
  let mut known : Array StepTimeout := #[]
  if f.timedOutMods.contains expectedMod then
    known := known.push { step := "build", msg := s!"timeout: {expectedMod} build exceeded time limit" }
  if f.envAuditTimedOut then
    known := known.push { step := "env_audit", msg := "timeout: chain env probe exceeded time limit" }
  let some recDoc := recDoc? | return { findings := errs, timeouts := known }
  if !errs.isEmpty then return { findings := errs, timeouts := known }
  let claims ← match unusedClaims recRel recDoc with
    | .ok cs => pure cs
    | .error e => return { findings := #[e], timeouts := known }
  let pf : PropProofFacts := {
    timedOutMods := f.timedOutMods, failedBuildMods := f.failedBuildMods, builtModules := f.builtModules,
    envAuditTimedOut := f.envAuditTimedOut, envAuditErr? := f.envAuditErr?,
    propMetaMap := f.propMetaMap, propElabMap := f.propElabMap
  }
  let lp ← match ← loadPropProofRuns inp pf u with
    | .ok x => pure x
    | .error fs =>
      return { findings := fs.filter (fun x => !x.key.startsWith "timeout:"), timeouts := known }

  let mut fs : Array Finding := #[]
  for (atStr, unusedList) in claims do
    let run ← match findRunForAt lp.runs atStr with
      | .ok r => pure r
      | .error err =>
        let k := if containsSub err "ambiguous" then s!"ambiguous_at:{segSafe atStr}" else s!"missing_at:{segSafe atStr}"
        fs := fs.push { key := k, msg := s!"{lp.recRel}: {err} in {lp.leanRel}" }
        continue
    if run.codeLines.isEmpty then
      fs := fs.push { key := s!"unused_empty:{segSafe atStr}", msg := s!"{lp.recRel}: unused passage '{clipStr atStr 40}' has no Lean beneath it" }
      continue
    let mut lineSet : Std.HashSet Nat := {}
    for ln in run.fileLineNums do lineSet := lineSet.insert ln
    for unm in unusedList do
      let matchingBinders := lp.elabInfo.fvarBinders.filter fun b =>
        b.userName == unm && lineSet.contains b.line
      if matchingBinders.isEmpty then
        fs := fs.push {
          key := s!"unused_missing:{segSafe unm}:{segSafe atStr}",
          msg := s!"{lp.recRel}: unused binding '{unm}' not found in elaborated binders beneath '{clipStr atStr 40}'"
        }
      else
        let mut hitLine? : Option Nat := none
        for b in matchingBinders do
          for use in lp.elabInfo.fvarUses do
            if use.fid == b.fid && hitLine?.isNone then
              hitLine? := some use.line
        if let some useLn := hitLine? then
          fs := fs.push {
            key := s!"unused:{segSafe unm}:{segSafe atStr}",
            msg := s!"{lp.recRel}: binding '{unm}' marked unused is referenced at {lp.leanRel}:{useLn}"
          }

  return CoreOut.ofLegacy fs

-- s5-smallest-e: `read_rec` and `toml` are gone; their cases are the implicit input causes on the record.
private def e12Causes : Array String := #[
  "build", "env_audit", "read_lean", "meta", "missing_prop", "elab", "scan",
  "ambiguous_at", "missing_at", "unused_empty", "unused_missing", "unused"
]

def control : Control := {
  id := "E12"
  family := "edition"
  scope := "unit"
  control := "Record unused names really unused"
  redWhen := "a listed name is used"
  upstream := "E04"
  release := "all"
  note := "Round 7: unused identifier binding not referenced later in scope"
  edges := #[{
    id := "record_unused"
    fromPats := #["proof:u"]
    toPat := "record:u"
    check := "record_unused"
    status := .built
    order := 120
    note := "E12: Names listed as unused in review/I/NN.toml are bound beneath their -- run and not used after binding"
  }]
  routes := #[{
    check := "record_unused"
    clean := "testdata/chain/clean"
    plant := "testdata/chain/bad-record-unused"
    target := "record:I.1"
    key := "unused:hUnused:Carry a construction cleanly."
    keyPrefix := "unused:"
  }]
  inputs := #["Elements/BookI/PropNN.lean", "review/I/NN.toml"]
  causes := e12Causes
  legacyCauses := e12Causes
}

end V1.Controls.E12

/-! ## Adapter -/

namespace V1.Controls.E12

open V1.Chain
open V1.Controls

def facts (ctx : ChainCtx) (_u : BookIUnit) : Facts := {
  timedOutMods := ctx.timedOutMods
  failedBuildMods := ctx.failedBuildMods
  builtModules := ctx.builtModules
  envAuditTimedOut := ctx.envAuditTimedOut
  envAuditErr? := ctx.envAuditErr?
  propMetaMap := ctx.propMetaMap
  propElabMap := ctx.propElabMap
}

def checks : Array (String × EdgeCheckFn) := #[
  ("record_unused", leanUnitAdapter core facts)
]

end V1.Controls.E12

namespace V1.Chain

def checkRecordUnused : EdgeCheckFn :=
  V1.Controls.leanUnitAdapter V1.Controls.E12.core V1.Controls.E12.facts

end V1.Chain
