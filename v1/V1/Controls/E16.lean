import V1.Common
import V1.Agree
import V1.Controls.Core
import V1.Controls.Adapt

/-!
# E16: links resolve

Tier `lean` (global). Moved verbatim from FIX6C `V1/Chain/Checks.lean` (`checkAgreeLinks`).

s5-smallest-e (S5 b01 review, astra): the declared Markdown sources are read first and fail closed
(`readTreeInput`); a `MANIFEST.tsv` present in any form (a symlink, a FIFO, empty) is read as an input, and one the
producer cannot parse is `input_malformed:MANIFEST.tsv`; a scanned directory reached through a symlink is
`input_unreadable` (`scannedDirErr?`); a timeout beside link findings is a timeout (`splitTimeouts`). Not decided
here: an absent `MANIFEST.tsv` (the edition's tree has none by the cut's rule, so absence cannot be told from a
deletion), and which references a page must keep (no inventory of required links is among this control's inputs).

s5-w2-e (S5 wave 2, the r44 reads): a `MANIFEST.tsv` with a header and no row is `input_empty`; each Markdown source a
manifest row adds is read as an input, fail closed, and a row under `.v1-inputs/` is `input_malformed:MANIFEST.tsv`;
an entry under a scanned directory that is not a regular file (a symlink, a FIFO) is `input_unreadable:<path>`; a
timeout the facts hold stays beside an input finding; a key segment taken from a link, a name or an error is hashed
when it would be empty or `E16` (`segSafe`). The link producer's own reads (`V1/Agree.lean`, before the core) are not
this file's: what it read through a link elsewhere in the tree is not seen here.
-/

namespace V1.Controls.E16

open V1.Chain
open V1.Controls

/-! ## Core -/

structure Facts where
  linksStructured : Array BookILinkFinding
  nameGatherErrs : Array String
  foundationBuildTimedOut : Bool
  foundationBuildOk : Bool
  failedBuildMods : Std.HashMap String String
  timedOutMods : Std.HashSet String
  envAuditTimedOut : Bool
  envAuditErr? : Option String
  nameChecks : Array NameCheck
  envNames : Std.HashSet String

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

/-- s5-smallest-e (the same in E16 and E17): a directory the producer walks, fail closed. Every component below the
    tree root must be a real directory: a symlink (or a file) there is `input_unreadable:<dir>`, since the walk
    (`isPathDir`, which follows links) would have read through it. An absent directory is no finding here: the
    declared files under it say what is missing. -/
private def scannedDirErr? (tree : System.FilePath) (dir : String) : IO (Option Finding) := do
  try
    let mut p ← IO.FS.realPath tree
    for seg in dir.splitOn "/" do
      p := p / seg
      let m ← try p.symlinkMetadata catch _ => return none
      if m.type != .dir then
        return some (inputUnreadable dir s!"{dir}: a symlink or non-directory where a scanned directory is")
    return none
  catch _ => return none

/-- The Markdown sources the link check is declared to read (`control.inputs`): the three fixed pages and, per unit,
    its page, commentary, reading and Heath text. -/
private def declaredSources (inp : CoreIn) : Array String := Id.run do
  let mut out : Array String := #["book/I/index.md", "book/I/front.md", "mishnah/intro/I.md"]
  for u in inp.units do
    let nn := pad2 u.num
    out := out ++ #[s!"book/I/{nn}.md", s!"mishnah/I/{nn}.md", s!"reading/I/{nn}.md", s!"heath/I/{nn}.md"]
  return out

/-- s5-w2-e (S5 wave 2, E16 hole 2): a link-, name- or error-derived key segment is its tagged hash when it is empty or
    holds an empty colon segment or one equal to the control id `E16`; an ordinary one is itself (the route's
    `link:book/I/index.md:missing.md:no such file: book/I/missing.md` is unchanged). -/
private def segSafe (s : String) : String :=
  if s.isEmpty || (s.splitOn ":").any (fun seg => seg.isEmpty || seg == "E16") then hashAnchor s else s

/-- A path as one key anchor: itself when it is a path anchor with no `:`, else its tagged hash. -/
private def pathKeyAnchor (rel : String) : String :=
  if anchorForm? rel == some "path" && !rel.contains ':' then rel else hashAnchor rel

/-- s5-w2-e (S5 wave 2, E16 hole 4): the entries under a scanned directory that are not regular files (a symlink, a
    FIFO, a device), each `input_unreadable:<path>`: a link to `book/I/escape.md`, a symlink out of the tree, or through
    a symlinked `book/I/ext/`, would have been resolved by the producer through it. The producer's own reads happen
    before the core (`V1/Agree.lean`, shared); the verdict fails closed here. -/
private def scannedEntryErrs (tree : System.FilePath) (dir : String) : IO (Array Finding) := do
  let root ← try IO.FS.realPath tree catch _ => pure tree
  let p := root / dir
  if !(← isPathDir p) then return #[]
  let entries? ← try pure (some (← walkTreeEntries p [] [] true)) catch _ => pure none
  let some entries := entries? | return #[inputUnreadable dir s!"{dir}: cannot be walked"]
  let mut errs : Array Finding := #[]
  for (sub, kind) in entries do
    if kind != .file then
      let rel := s!"{dir}/{sub}"
      errs := errs.push (inputUnreadable (pathKeyAnchor rel) s!"{rel}: a symlink or special entry under {dir}")
  return errs

/-- s5-w2-e (S5 wave 2, E16 holes 1, 5): a present, readable `MANIFEST.tsv` as the producer reads it, held to more.
    A header with no row lists no source (`input_empty:MANIFEST.tsv`); a row the producer would add as a link source
    (a canonical `.md` path, not a later book's, not under `v1/`) that names the private inputs folder `.v1-inputs/`
    is `input_malformed:MANIFEST.tsv`; any other such row is read as a declared input, fail closed (`readTreeInput`:
    absent, a symlink on its path, a FIFO, unreadable or oversized are `input_*:<path>`; an empty page has no link to
    resolve and is not refused here, unlike the fixed declared sources). A manifest the producer cannot parse is left
    to its own diagnostic (`input_malformed:MANIFEST.tsv` below). -/
private def manifestErrs (tree : System.FilePath) (txt : String) (declared : Array String) : IO (Array Finding) := do
  let lines := splitNonEmptyLines txt
  if lines.isEmpty || lines[0]! != "path\tsha256" then return #[]
  if lines.size == 1 then return #[inputEmpty "MANIFEST.tsv" "MANIFEST.tsv: a header with no row"]
  let mut errs : Array Finding := #[]
  for line in lines.extract 1 lines.size do
    match line.splitOn "\t" with
    | [rawRel, digest] =>
      if digest.isEmpty then continue
      let .ok rel := canonTreeRelPath rawRel | continue
      if !(rel.endsWith ".md" && !isLaterBookMdRel rel && !rel.startsWith "v1/") then continue
      if (rel.splitOn "/").any (· == ".v1-inputs") then
        errs := errs.push (inputMalformed "MANIFEST.tsv" s!"MANIFEST.tsv: row {rel} names the private inputs folder")
      else if !declared.contains rel then
        if let .error e ← readTreeInput tree rel then
          if !e.key.startsWith "input_empty:" then
            errs := errs.push { e with key := mkKey (keyCause e.key) [segSafe rel] }
    | _ => continue
  return errs

def core (inp : CoreIn) (f : Facts) : IO CoreOut := do
  -- s5-smallest-e (S5 E16 F1, F2, F5): the declared inputs first, fail closed. A declared source absent, empty or
  -- unreadable is `input_*` (the producer dropped it and checked nothing); a `MANIFEST.tsv` that is there in any form
  -- (a symlink, a FIFO, empty) is read as any input, where the producer took a non-regular one for "no manifest"; a
  -- scanned directory reached through a symlink is `input_unreadable`. An absent `MANIFEST.tsv` stays "no manifest":
  -- the edition's own tree has none (`v1 cut` reserves the name and writes it into the cut), and the production chain
  -- runs on that tree (README).
  -- s5-w2-e (S5 wave 2, E16 holes 1, 3, 4, 5): a header-only manifest is `input_empty`, a manifest row is read as
  -- an input (or refused, under `.v1-inputs/`), an entry under a scanned directory that is not a regular file is
  -- `input_unreadable`, and a timeout the facts hold stays beside an input finding.
  let declared := declaredSources inp
  let mut inErrs : Array Finding := #[]
  for rel in declared do
    if let .error e ← readTreeInput inp.tree rel then inErrs := inErrs.push e
  let manifestPresent ← try
      let _ ← (inp.tree / "MANIFEST.tsv").symlinkMetadata
      pure true
    catch e =>
      match e with
      | .noFileOrDirectory .. => pure false
      | _ => pure true
  if manifestPresent then
    match ← readTreeInput inp.tree "MANIFEST.tsv" with
    | .error e => inErrs := inErrs.push e
    | .ok txt => inErrs := inErrs ++ (← manifestErrs inp.tree txt declared)
  for dir in #["book/I", "heath/I", "mishnah/I", "reading/I", "mishnah/intro"] do
    match ← scannedDirErr? inp.tree dir with
    | some e => inErrs := inErrs.push e
    | none => inErrs := inErrs ++ (← scannedEntryErrs inp.tree dir)
  if !inErrs.isEmpty then
    let mut known : Array StepTimeout := #[]
    if f.foundationBuildTimedOut then
      known := known ++ (splitTimeouts (foundationBuildTimeoutFindings inp.units f.failedBuildMods f.timedOutMods)).timeouts
    if f.envAuditTimedOut then
      known := known.push { step := "env_audit", msg := "timeout: chain env probe exceeded time limit" }
    return { findings := inErrs, timeouts := known }
  let mut fs : Array Finding := #[]
  for lf in f.linksStructured do
    -- s5-smallest-e: a manifest the producer could not read is the declared input's malformation.
    if lf.stableKey == "input_error:manifest" then
      fs := fs.push (inputMalformed "MANIFEST.tsv" lf.msg)
    else
      fs := fs.push { key := s!"link:{segSafe lf.stableKey}", msg := lf.msg }
  for err in f.nameGatherErrs do
    fs := fs.push { key := s!"name_gather:{segSafe err}", msg := err }
  -- s5-smallest-e (S5 E16 F4): a timeout beside link findings is a timeout, not one more finding (`splitTimeouts`).
  if f.foundationBuildTimedOut || !f.foundationBuildOk then
    let out := if f.foundationBuildTimedOut then
        splitTimeouts (fs ++ foundationBuildTimeoutFindings inp.units f.failedBuildMods f.timedOutMods)
      else CoreOut.ofFindings (fs.push { key := "build:foundations", msg := "foundation build failed" })
    return if f.envAuditTimedOut then
        out ++ CoreOut.ofTimeout "env_audit" "timeout: chain env probe exceeded time limit"
      else out
  if f.envAuditTimedOut then
    return splitTimeouts (fs.push { key := "timeout:env_audit", msg := "timeout: chain env probe exceeded time limit" })
  if let some ae := f.envAuditErr? then
    return CoreOut.ofFindings (fs.push { key := "env_audit", msg := ae })

  let indexFiles := inp.nodeFiles.getD "index" #["book/I/index.md", "book/I/front.md", "mishnah/intro/I.md"]
  let mut reportedUnowned : Std.HashSet String := {}
  for nc in f.nameChecks do
    match inp.fileToNodes[nc.rel]? with
    | none =>
      if !reportedUnowned.contains nc.rel then
        reportedUnowned := reportedUnowned.insert nc.rel
        fs := fs.push { key := s!"orphan_file:{segSafe nc.rel}", msg := s!"charter-unowned file {nc.rel} is not assigned to any chain node" }
    | some owners =>
      if owners.isEmpty then
        if !reportedUnowned.contains nc.rel then
          reportedUnowned := reportedUnowned.insert nc.rel
          fs := fs.push { key := s!"orphan_file:{segSafe nc.rel}", msg := s!"file {nc.rel} has 0 owning chain nodes" }
      else if owners.size > 1 then
        if !reportedUnowned.contains nc.rel then
          reportedUnowned := reportedUnowned.insert nc.rel
          fs := fs.push { key := s!"ambiguous_owner:{segSafe nc.rel}", msg := s!"file {nc.rel} owned by multiple chain nodes ({String.intercalate ", " owners.toList})" }
    if indexFiles.contains nc.rel then
      if !resolveInEnv f.envNames nc.extraNs nc.id && !nc.allowShortLocal then
        fs := fs.push { key := s!"name:{segSafe nc.rel}:{segSafe nc.id}", msg := s!"{nc.rel}:{nc.lineNo}: unresolved Lean name `{nc.id}`" }
  return splitTimeouts fs

def control : Control := {
  id := "E16"
  family := "edition"
  scope := "unit"
  control := "Links resolve"
  redWhen := "a broken link"
  upstream := "E13"
  release := "all"
  note := "Wrapped v1 agree link and anchor resolution check"
  edges := #[{
    id := "agree_links"
    fromPats := #["page:u", "commentary:u"]
    toPat := "index"
    check := "agree_links"
    status := .built
    order := 230
    note := "Markdown/HTML links and anchors resolve across Book I pages, commentary, and index"
  }]
  routes := #[{
    check := "agree_links"
    clean := "testdata/chain/clean"
    plant := "testdata/chain/bad-agree-links"
    target := "index"
    key := "link:book/I/index.md:missing.md:no such file: book/I/missing.md"
    keyPrefix := "link:"
  }]
  inputs := #[
    "book/I/index.md", "book/I/front.md", "mishnah/intro/I.md",
    "book/I/NN.md", "mishnah/I/NN.md", "reading/I/NN.md", "heath/I/NN.md", "MANIFEST.tsv"
  ]
  causes := #["link", "name_gather", "build", "env_audit", "orphan_file", "ambiguous_owner", "name"]
  legacyCauses := #["*"]
}

end V1.Controls.E16

/-! ## Adapter -/

namespace V1.Controls.E16

open V1.Chain
open V1.Controls

def facts (ctx : ChainCtx) : Facts := {
  linksStructured := ctx.linksStructured
  nameGatherErrs := ctx.nameGatherErrs
  foundationBuildTimedOut := ctx.foundationBuildTimedOut
  foundationBuildOk := ctx.foundationBuildOk
  failedBuildMods := ctx.failedBuildMods
  timedOutMods := ctx.timedOutMods
  envAuditTimedOut := ctx.envAuditTimedOut
  envAuditErr? := ctx.envAuditErr?
  nameChecks := ctx.nameChecks
  envNames := ctx.envNames
}

def checks : Array (String × EdgeCheckFn) := #[
  ("agree_links", leanGlobalAdapter core facts)
]

end V1.Controls.E16

namespace V1.Chain

def checkAgreeLinks : EdgeCheckFn :=
  V1.Controls.leanGlobalAdapter V1.Controls.E16.core V1.Controls.E16.facts

end V1.Chain
