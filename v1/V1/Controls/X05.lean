import V1.Common
import V1.Chain.Inputs
import V1.Controls.Core
import V1.Controls.Adapt

/-!
# X05: overlap catalogue rows bound into every read set

Owns two edges:
- `overlaps_audit` (tier `lean`, global): reads Audit build/probe/kernel state and `docs/reports/overlaps.md`.
- `overlaps_record` (tier `file`, unit): reads `inp.overlap*` and `review/I/NN.toml`.

Moved verbatim from FIX6C `V1/Chain/Checks.lean` (`checkOverlapsAudit`, `checkOverlapsRecord`).

s5-smallest-e (S5 b01 review, astra): both cores read the catalogue as a declared input, fail closed
(`catalogueErrs`: `input_*`, `heading`, and a heading with no row is `input_empty`); the record core reads the record
the same way (`readTreeInput`), a wrong-typed `overlaps` is `input_malformed`; its content hashes are tagged hash
anchors and an empty rule or kind leaves no empty key segment; the audit core keeps a timeout beside a finding as a
timeout (`splitTimeouts`). The catalogue's own parse keys keep their FIX5 form (`Tests.lean` holds them). Not
decided here: a row deleted with its binding (no inventory of required rows), and whether any reader received a
bound row (no read-set evidence is among this control's inputs).

s5-w2-e (S5 wave 2, the r44 reads): the audit core reads the declared `Audit.lean` as an input, fail closed, and a
catalogue none of whose rows names a unit of the tree is `no_row_bound`; an overlap entry's `rule`, `kind`, `note` or
`row_digest` that is present and not a string is `input_malformed`; the rule, kind and row id in a key are hashed when
they would leave an empty segment or one equal to `X05` (`segSafe`). The catalogue the loader parsed
(`parseOverlapsCatalogue`, before the core) is read by the shared producer, not here.
-/

namespace V1.Controls.X05

open V1.Chain
open V1.Controls

/-! ## Core -/

structure OverlapsAuditFacts where
  buildTimedOut : Bool
  auditBuildTimedOut : Bool
  auditBuildOk : Bool
  envAuditTimedOut : Bool
  envAuditErr? : Option String
  sorryMods : Std.HashSet String
  sorryDeclMods : Array (String × String)
  declaredAxiomMods : Std.HashMap String String
  kernel : IO ChainKernelState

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

private def catRel : String := "docs/reports/overlaps.md"

/-- s5-smallest-e (S5 X05 F1, F3, F7): the catalogue as a declared input, fail closed. Absent, unreadable (a symlink
    on its path, a FIFO) or empty is `input_*`; present with no `## Current overlaps` is `heading` (as before); a
    heading with no row under it binds nothing and is `input_empty`, since the check's red is "no row bound". -/
private def catalogueErrs (inp : CoreIn) : IO (Array Finding) := do
  if let .error e ← readTreeInput inp.tree catRel then return #[e]
  if !inp.overlapHeadingOk then
    return #[{ key := "heading", msg := "docs/reports/overlaps.md missing '## Current overlaps'" }]
  if inp.overlapRows.isEmpty && inp.overlapParseErrs.isEmpty then
    return #[inputEmpty catRel s!"{catRel}: no row under '## Current overlaps'"]
  return #[]

def overlapsAuditCore (inp : CoreIn) (f : OverlapsAuditFacts) : IO CoreOut := do
  let mut fs : Array Finding := #[]
  let catErrs ← catalogueErrs inp
  fs := fs ++ catErrs
  -- s5-w2-e (S5 wave 2, X05 hole 2): the declared `Audit.lean` is read as an input, fail closed (absent, a symlink on
  -- its path, a FIFO, empty are `input_*:Audit.lean`), whatever the build and the kernel report.
  if let .error e ← readTreeInput inp.tree "Audit.lean" then fs := fs.push e
  -- s5-w2-e (S5 wave 2, X05 hole 1): a catalogue none of whose rows names a unit of the tree binds no row anywhere
  -- (each record core then passes with nothing to bind): the check's red, "no row bound".
  if catErrs.isEmpty && inp.overlapParseErrs.isEmpty && !inp.units.isEmpty &&
      !inp.overlapRows.any (fun r => r.refs.any (fun ref => inp.units.any (·.short == ref))) then
    fs := fs.push {
      key := "no_row_bound"
      msg := s!"{catRel}: no row under '## Current overlaps' names a unit of the tree ({inp.overlapRows.size} row(s))"
    }
  for pe in inp.overlapParseErrs do
    fs := fs.push { key := pe.key, msg := s!"docs/reports/overlaps.md: {pe.msg}" }
  if f.buildTimedOut || f.auditBuildTimedOut then
    fs := fs.push { key := "timeout:build", msg := "timeout: Audit module build exceeded time limit" }
  else if !f.auditBuildOk then
    fs := fs.push { key := "build", msg := "Audit module build failed" }
  if f.envAuditTimedOut then
    fs := fs.push { key := "timeout:env_audit", msg := "timeout: chain env probe exceeded time limit" }
  else if let some ae := f.envAuditErr? then
    fs := fs.push { key := "env_audit", msg := ae }
  if f.auditBuildOk then
    let ks ← f.kernel
    let mut auditSeen := false
    let mut auditFailed := false
    let mut auditTimedOut := false
    for (r, o) in ks.outcomes.toList do
      if isAuditMod r then
        auditSeen := true
        match o with
        | .pass => pure ()
        | .fail _ => auditFailed := true
        | .timeout _ _ => auditTimedOut := true
    if !auditSeen || auditFailed then
      fs := fs.push { key := "audit_kernel", msg := "leanchecker failed on Audit" }
    if auditTimedOut then
      fs := fs.push { key := "timeout:leanchecker", msg := "timeout: leanchecker on Audit exceeded time limit" }
  for m in f.sorryMods.toArray do
    if isAuditMod m then
      fs := fs.push { key := s!"audit_sorry:{m}", msg := s!"sorry detected in {m}" }
  for (declName, dm) in f.sorryDeclMods do
    if isAuditMod dm then
      fs := fs.push { key := s!"audit_sorry:{dm}:{declName}", msg := s!"sorry detected in {declName} ({dm})" }
  for (axName, mod) in f.declaredAxiomMods.toList do
    if isAuditMod mod then
      fs := fs.push { key := s!"audit_ax:{axName}", msg := s!"extra axiom {axName} in {mod}" }
  -- s5-smallest-e (S5 X05 F5): a timeout beside a finding is a timeout, not one more finding.
  return splitTimeouts fs

private def normRuleName (s : String) : String :=
  stripPrefixIf (stripPrefixIf (stripPrefixIf s "Elements.") "Tacit.") "Elements.Tacit."

private structure RecOverlapEntry where
  rule : String
  kind : String
  note : String
  rowDigest : String
  deriving Inhabited

/-- s5-w2-e (S5 wave 2, X05 hole 4): an overlap entry's string field: absent is `""` (the missing-field causes say so),
    present and not a string (`note = 123`) is the record's malformation, never read as `""`. -/
private def entryStr (v : Base.Value) (field : String) : Except String String :=
  match valField? v field with
  | none => .ok ""
  | some fv =>
    match valStr? fv with
    | some s => .ok s
    | none => .error s!"overlap entry: '{field}' is not a string"

private def parseRecOverlapEntries (recDoc : Base.Value) : Except String (Array RecOverlapEntry) := do
  let parseOne := fun (v : Base.Value) =>
    match valDict? v with
    | none => Except.error "overlap entry is not a table"
    | some _ => do
      let rule ← entryStr v "rule"
      let kind ← entryStr v "kind"
      let note ← entryStr v "note"
      let rowDigest ← entryStr v "row_digest"
      return { rule, kind, note, rowDigest }
  let mut out : Array RecOverlapEntry := #[]
  if let some ov := valField? recDoc "overlap" then
    match valList? ov with
    | some arr =>
      for v in arr do out := out.push (← parseOne v)
    | none =>
      out := out.push (← parseOne ov)
  -- s5-smallest-e (S5 X05 F3): a plural `overlaps` that is not an array is the record's malformation, never ignored.
  if let some ovv := valField? recDoc "overlaps" then
    let some ovs := valList? ovv | throw "'overlaps' is not an array of tables"
    for v in ovs do out := out.push (← parseOne v)
  return out

/-- s5-smallest-e (S5 X05 F4): a record-derived anchor with an empty segment is its tagged hash instead.
    s5-w2-e (S5 wave 2, X05 hole 3): so is one with a segment equal to the control id `X05`. -/
private def segSafe (s : String) : String :=
  if s.isEmpty || (s.splitOn ":").any (fun seg => seg.isEmpty || seg == "X05") then hashAnchor s else s

def overlapsRecordCore (inp : CoreIn) (u : BookIUnit) : IO CoreOut := do
  let catErrs ← catalogueErrs inp
  if !catErrs.isEmpty then return CoreOut.ofFindings catErrs
  if !inp.overlapParseErrs.isEmpty then
    let mut pfs : Array Finding := #[]
    for pe in inp.overlapParseErrs do
      pfs := pfs.push { key := pe.key, msg := s!"docs/reports/overlaps.md: {pe.msg}" }
    return CoreOut.ofFindings pfs
  let nn := pad2 u.num
  let recRel := s!"review/I/{nn}.toml"
  -- s5-smallest-e (S5 X05 F3, F7): the record is a declared input, read fail closed (`readTreeInput`); TOML that
  -- does not parse, or an overlap entry of the wrong type, is `input_malformed`, empty TOML `input_empty`.
  let recTxt ← match ← readTreeInput inp.tree recRel with
    | .ok t => pure t
    | .error e => return CoreOut.ofFindings #[e]
  let recDoc ← match parseTomlStr recTxt with
    | .ok d => pure d
    | .error err => return CoreOut.ofFindings #[inputMalformed recRel s!"{recRel}: {err}"]
  if ((valDict? recDoc).getD #[]).isEmpty then
    return CoreOut.ofFindings #[inputEmpty recRel s!"{recRel}: no table or key"]
  let recEntries ← match parseRecOverlapEntries recDoc with
    | .ok es => pure es
    | .error err => return CoreOut.ofFindings #[inputMalformed recRel s!"{recRel}: {err}"]

  let unitRows := inp.overlapRows.filter (fun r => r.refs.contains u.short)
  if unitRows.isEmpty then
    if !recEntries.isEmpty then
      return CoreOut.ofFindings #[{ key := "unexpected_overlap", msg := s!"{recRel} has [overlap] but {u.short} has no row under ## Current overlaps" }]
    return {}
  if recEntries.isEmpty then
    return CoreOut.ofFindings #[{ key := "missing_overlap", msg := s!"{u.short} has {unitRows.size} overlap row(s) in docs/reports/overlaps.md, missing [overlap] in {recRel}" }]

  -- s5-smallest-e (S5 X05 F4): the tagged hash anchor (`h` and 12 hex digits), never bare hex.
  let recOverlapContentHash := fun (re : RecOverlapEntry) =>
    let norm := s!"{trimStr re.rule}\x00{trimStr re.kind}\x00{wsCollapse (trimStr re.note)}\x00{trimStr re.rowDigest}"
    hashAnchor norm

  let mut fs : Array Finding := #[]
  for idx in [:recEntries.size] do
    let re := recEntries[idx]!
    let rT := trimStr re.rule
    let kT := trimStr re.kind
    let h := recOverlapContentHash re
    -- s5-w2-e (S5 wave 2, X05 hole 3): the rule and the kind in these anchors are `segSafe` too (`kind = "a::b"`).
    if rT.isEmpty then
      let anchor := if kT.isEmpty then h else s!"{segSafe kT}:{h}"
      fs := fs.push { key := s!"missing_rule:{anchor}", msg := s!"{recRel}: overlap entry #{idx + 1} missing rule" }
    if kT.isEmpty then
      let anchor := if rT.isEmpty then h else s!"{segSafe rT}:{h}"
      fs := fs.push { key := s!"missing_kind:{anchor}", msg := s!"{recRel}: overlap entry #{idx + 1} missing kind" }
    if kT == "step" && (trimStr re.note).isEmpty then
      let anchor := if rT.isEmpty then s!"{kT}:{h}" else s!"{segSafe rT}:{kT}"
      fs := fs.push { key := s!"missing_note:{anchor}", msg := s!"{recRel}: overlap entry #{idx + 1} kind='step' requires note" }

  let entryMatchesRow := fun (re : RecOverlapEntry) (row : OverlapRow) =>
    let rNorm := normRuleName re.rule
    !re.rule.isEmpty && re.kind == row.kindPrefix &&
    row.rules.any (fun rr => normRuleName rr == rNorm)

  let mut usedEntry : Array Bool := Array.replicate recEntries.size false
  for row in unitRows do
    let mut exactIdx? : Option Nat := none
    let mut structIdx? : Option Nat := none
    for idx in [:recEntries.size] do
      if usedEntry[idx]! then continue
      let re := recEntries[idx]!
      if entryMatchesRow re row then
        if structIdx?.isNone then structIdx? := some idx
        if re.rowDigest == row.rowDigest then
          exactIdx? := some idx
          break
    match exactIdx? with
    | some idx =>
      usedEntry := usedEntry.set! idx true
    | none =>
      match structIdx? with
      | some idx =>
        usedEntry := usedEntry.set! idx true
        let re := recEntries[idx]!
        if re.rowDigest.isEmpty then
          fs := fs.push {
            key := s!"missing_digest:{segSafe row.rowId}",
            msg := s!"{recRel}: overlap entry for row '{row.rowId}' missing row_digest '{row.rowDigest}'"
          }
        else
          fs := fs.push {
            key := s!"digest_mismatch:{segSafe row.rowId}",
            msg := s!"{recRel}: overlap row_digest '{re.rowDigest}' != '{row.rowDigest}' for row '{row.rowId}'"
          }
      | none =>
        fs := fs.push {
          key := s!"unbound_row:{segSafe row.rowId}",
          msg := s!"{recRel}: unbound overlap row '{row.rowId}' (kind={row.kindPrefix}) for {u.short}"
        }

  for idx in [:recEntries.size] do
    if !usedEntry[idx]! then
      let re := recEntries[idx]!
      let rT := trimStr re.rule
      let kT := trimStr re.kind
      -- s5-smallest-e (S5 X05 F4): an empty rule or kind never leaves an empty segment (`extra_overlap::step`).
      let h := recOverlapContentHash re
      let extraId :=
        if !rT.isEmpty && !kT.isEmpty then s!"{segSafe rT}:{segSafe kT}"
        else if !rT.isEmpty then s!"{segSafe rT}:{h}"
        else if !kT.isEmpty then s!"{segSafe kT}:{h}"
        else s!"empty:{h}"
      fs := fs.push {
        key := s!"extra_overlap:{extraId}",
        msg := s!"{recRel}: extra overlap entry ({re.rule}, {re.kind}) matches no unbound catalogue row for {u.short}"
      }
  return CoreOut.ofLegacy fs

-- s5-smallest-e: `missing_cat`, `read_rec`, `toml` and `overlap_toml` are gone; their cases are the implicit input
-- causes on the catalogue and the record.
private def x05Causes : Array String := #[
  "heading", "malformed_row", "build", "env_audit", "audit_kernel", "audit_sorry", "audit_ax",
  "unexpected_overlap", "missing_overlap", "missing_rule", "missing_kind",
  "missing_note", "missing_digest", "digest_mismatch", "unbound_row", "extra_overlap"
]

def control : Control := {
  id := "X05"
  family := "edition"
  scope := "book"
  control := "Overlap catalogue rows bound into every read set"
  redWhen := "no row bound"
  upstream := "-"
  release := "all"
  note := "v1 reads Current overlaps heading bug fixed; overlaps_record binds rows into chain"
  edges := #[
    { id := "overlaps_audit", fromPats := #["foundations"], toPat := "overlaps", check := "overlaps_audit",
      status := .built, order := 150,
      note := "docs/reports/overlaps.md has ## Current overlaps and Audit/ compiles with 0 sorry and no extra axioms" },
    { id := "overlaps_record", fromPats := #["overlaps"], toPat := "record:u", check := "overlaps_record",
      status := .built, order := 160,
      note := "Overlap catalogue rows under ## Current overlaps for unit u match review/I/NN.toml [overlap]" }
  ]
  routes := #[{
    check := "overlaps_record"
    clean := "testdata/chain/clean"
    plant := "testdata/chain/bad-overlaps-record"
    target := "record:I.1"
    key := "unbound_row:I.1:Postulate1:step"
    keyPrefix := "unbound_row:"
  }]
  inputs := #["docs/reports/overlaps.md", "review/I/NN.toml", "Audit.lean"]
  -- s5-w2-e (S5 wave 2, X05 hole 1): `no_row_bound` is new, so never legacy.
  causes := x05Causes ++ #["no_row_bound"]
  legacyCauses := x05Causes
  cores := #[("overlaps_record", .unit overlapsRecordCore)]
}

end V1.Controls.X05

/-! ## Adapter -/

namespace V1.Controls.X05

open V1.Chain
open V1.Controls

def overlapsAuditFacts (ctx : ChainCtx) : OverlapsAuditFacts := {
  buildTimedOut := ctx.buildTimedOut
  auditBuildTimedOut := ctx.auditBuildTimedOut
  auditBuildOk := ctx.auditBuildOk
  envAuditTimedOut := ctx.envAuditTimedOut
  envAuditErr? := ctx.envAuditErr?
  sorryMods := ctx.sorryMods
  sorryDeclMods := ctx.sorryDeclMods
  declaredAxiomMods := ctx.declaredAxiomMods
  kernel := ensureKernelChecked ctx
}

def checks : Array (String × EdgeCheckFn) := #[
  ("overlaps_audit", leanGlobalAdapter overlapsAuditCore overlapsAuditFacts)
]

end V1.Controls.X05

namespace V1.Chain

def checkOverlapsAudit : EdgeCheckFn :=
  V1.Controls.leanGlobalAdapter V1.Controls.X05.overlapsAuditCore V1.Controls.X05.overlapsAuditFacts

def checkOverlapsRecord : EdgeCheckFn :=
  V1.Controls.fileCoreAdapter (.unit V1.Controls.X05.overlapsRecordCore)

end V1.Chain
