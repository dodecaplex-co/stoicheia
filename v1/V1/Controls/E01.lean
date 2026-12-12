import V1.Common
import V1.Agree
import V1.Controls.Core
import V1.Controls.Adapt

/-!
# E01: Heath's words are the Lean's: enunciation = main docstring; Euclid's sentences = the -- lines, in order

Tier `lean` (unit). Moved verbatim from FIX6C `V1/Chain/Checks.lean` (`checkAgreeFidelity`).

s5-smallest-e (S5 b01 review, astra): the two declared inputs are read first and fail closed (`readTreeInput`:
`input_missing`, `input_unreadable` for a symlink, FIFO or other non-regular entry, `input_malformed`,
`input_empty`), so a missing Lean file is no longer masked by its build result; a Heath text that does not parse, or
has no proof paragraph, is `input_malformed:heath/I/NN.md`. That the Heath text is complete against Heath's page is
E21's (`heath_transcription`), not this comparison's.

s5-w2-e (S5 wave 2, the r44 reads): an empty enunciation is `input_malformed:heath/I/NN.md` too; a timeout the facts
hold stays beside an input finding; Euclid's sentences are the proof's real `--` line comments (`euclidProofWords`:
never a `--` inside a string literal or a block comment, never a body cut inside a block comment); a key segment taken
from a cited name or an error is hashed when it would be empty or `E01` (`segSafe`). Not decided here: Euclid's
sentence removed from both texts alike (no retained text is among this control's inputs), and the reads of the
shared producers (`gatherNameChecks`, before the core).
-/

namespace V1.Controls.E01

open V1.Chain
open V1.Controls

/-! ## Core -/

structure Facts where
  timedOutMods : Std.HashSet String
  failedBuildMods : Std.HashMap String String
  builtModules : Array String
  envAuditTimedOut : Bool
  envAuditErr? : Option String
  nameGatherErrs : Array String
  propMetaMap : Std.HashMap Nat PropDeclMeta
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

/-- s5-w2-e (S5 wave 2, E01 hole 2): a comment- or error-derived key segment (a cited name, a gather error) is its
    tagged hash when it is empty or holds an empty colon segment or one equal to the control id `E01`, so a citation
    `` `E01` `` or `` `«a::b»` `` never leaves a key the grammar refuses; an ordinary name or path is itself. -/
private def segSafe (s : String) : String :=
  if s.isEmpty || (s.splitOn ":").any (fun seg => seg.isEmpty || seg == "E01") then hashAnchor s else s

/-- s5-w2-e (S5 wave 2, E01 hole 3): the timeouts the facts already hold for this unit (its module's build, the env
    probe), kept beside an input finding: a missing input is red, and the known timeout is not lost with it. -/
private def knownTimeouts (f : Facts) (expectedMod : String) : Array StepTimeout := Id.run do
  let mut ts : Array StepTimeout := #[]
  if f.timedOutMods.contains expectedMod then
    ts := ts.push { step := "build", msg := s!"timeout: {expectedMod} build exceeded time limit" }
  if f.envAuditTimedOut then
    ts := ts.push { step := "env_audit", msg := "timeout: chain env probe exceeded time limit" }
  return ts

private def bodyBoundaryPrefixes : Array String := #[
  "end ", "theorem ", "lemma ", "def ", "structure ", "inductive ",
  "instance ", "axiom ", "opaque ", "private ", "protected ",
  "namespace ", "section ", "@[", "/--", "/-!"
]

/-- s5-w2-e (S5 wave 2, E01 hole 4): Euclid's sentences of the proposition, the `--` lines of its proof. The body is
    `proofBodyAfterDecl`'s (from the declaration's name to its end, then on to the next declaration-like line), except
    that a line inside a block comment of the whole file (`sc`, its scan) is never that boundary, so a trailing
    `/- ... theorem fake -/` is not cut in two. Its words are those of its real line comments: each `--` comment the
    body's own scan finds alone on its line (no code before it), never a `--` inside a string literal or a block
    comment; a body that does not scan is an error, never an empty text. Declaration-line inline comments
    and comments after a subsequent command boundary do not contribute. -/
private def euclidProofWords (lSrc : String) (sc : Fidelity.ScanResult) (pm : PropDeclMeta) :
    Except String String := do
  if pm.selEndLine == 0 then return ""
  let lines := (lSrc.splitOn "\n").toArray
  let startIdx := pm.selEndLine - 1
  if startIdx >= lines.size then return ""
  let a := Fidelity.chars lSrc
  let mut inBlock : Std.HashSet Nat := {}
  for (i, j) in sc.comments do
    if j > i && Fidelity.starts a i "/-" then
      let sl := Fidelity.lineAt a i - 1
      let el := Fidelity.lineAt a (j - 1) - 1
      for k in [sl + 1 : el + 1] do
        inBlock := inBlock.insert k
  let limit := match pm.nextDeclLine? with
    | some nl => min lines.size (nl - 1)
    | none => lines.size
  let mut parts : Array String := #[String.ofList (lines[startIdx]!.toList.drop pm.selEndCol)]
  let mut idx := startIdx + 1
  while idx < limit do
    let ln := lines[idx]!
    let t := trimStr ln
    if idx + 1 > pm.endLine && !inBlock.contains idx &&
        (t == "end" || t == "section" || bodyBoundaryPrefixes.any (fun p => t.startsWith p)) then
      break
    parts := parts.push ln
    idx := idx + 1
  let body := String.intercalate "\n" parts.toList
  let bsc ← Fidelity.scan body
  let b := Fidelity.chars body
  let codeLines := ((String.ofList bsc.code.toList).splitOn "\n").toArray
  let mut words : Array String := #[]
  for (i, j) in bsc.comments do
    let cText := Fidelity.slice b i j
    if !cText.startsWith "--" then continue
    if Fidelity.lineAt b i == 1 &&
        !(trimStr (String.ofList (lines[startIdx]!.toList.take pm.selEndCol))).isEmpty then continue
    if !(trimStr (codeLines[Fidelity.lineAt b i - 1]?.getD "x")).isEmpty then continue
    let raw := String.ofList ((cText.toList.drop 2).takeWhile fun c => c != '\n')
    let rest := match raw.toList with
      | c :: cs => if c.isWhitespace then String.ofList cs else raw
      | [] => ""
    words := words.push rest
  return " ".intercalate words.toList

def core (inp : CoreIn) (f : Facts) (u : BookIUnit) : IO CoreOut := do
  let nn := pad2 u.num
  let leanRel := s!"Elements/BookI/Prop{nn}.lean"
  let heathRel := s!"heath/I/{nn}.md"
  let expectedMod := unitExpectedMod u
  let mut fs : Array Finding := #[]
  -- s5-smallest-e (S5 E01 F2, F3): both declared inputs first, fail closed, before a build result can mask them.
  let lRead ← readTreeInput inp.tree leanRel (noCR := true)
  let hRead ← readTreeInput inp.tree heathRel (noCR := true)
  let inputErrs : Array Finding := #[lRead, hRead].filterMap fun r => match r with
    | .error e => some e
    | .ok _ => none
  if !inputErrs.isEmpty then return { findings := inputErrs, timeouts := knownTimeouts f expectedMod }
  let lSrc := match lRead with | .ok s => s | .error _ => ""
  let hSrc := match hRead with | .ok s => s | .error _ => ""
  if f.timedOutMods.contains expectedMod then
    return { timeouts := knownTimeouts f expectedMod }
  if let some modErr := f.failedBuildMods[expectedMod]? then
    return {
      findings := #[{ key := s!"build:{expectedMod}", msg := s!"{expectedMod} build failed: {clipStr (trimStr modErr) 80}" }],
      timeouts := knownTimeouts f expectedMod }
  if !f.builtModules.contains expectedMod then
    return {
      findings := #[{ key := s!"build:{expectedMod}", msg := s!"{expectedMod} did not build" }],
      timeouts := knownTimeouts f expectedMod }
  if f.envAuditTimedOut then
    return CoreOut.ofTimeout "env_audit" "timeout: chain env probe exceeded time limit"
  if let some ae := f.envAuditErr? then
    return CoreOut.ofFindings #[{ key := "env_audit", msg := ae }]

  let ownedProof := inp.nodeFiles.getD s!"proof:{u.short}" #[leanRel]
  for err in hasNameGatherErrFor f.nameGatherErrs ownedProof do
    fs := fs.push { key := s!"name_gather:{segSafe err}", msg := err }

  do
    match Fidelity.scan lSrc with
    | .error err => fs := fs.push { key := "scan_lean", msg := s!"{leanRel}: {err}" }
    | .ok sc =>
      match f.propMetaMap[u.num]? with
      | none => fs := fs.push { key := "meta", msg := s!"{leanRel}: missing probe metadata" }
      | some pm =>
        if !pm.exists_ then
          fs := fs.push { key := "exists", msg := s!"{leanRel}: Elements.BookI.Prop{u.num} not found" }
        else if pm.module != expectedMod then
          fs := fs.push { key := "module", msg := s!"{leanRel}: declared in {pm.module}, expected {expectedMod}" }
        else
          match pm.doc? with
          | none => fs := fs.push { key := "doc_missing", msg := s!"{leanRel}: Prop{u.num} missing docstring" }
          | some doc =>
            match parseHeathText hSrc with
            | .error err => fs := fs.push (inputMalformed heathRel s!"{heathRel}: {err}")
            -- s5-smallest-e (S5 E01 F1): Heath's text with its proof paragraphs gone is no text of a proposition;
            -- with the `--` lines gone as well the two empty proofs agreed, and the check passed.
            -- s5-w2-e (S5 wave 2, E01 hole 1): the same of an enunciation emptied to `* *` beside a blank docstring.
            | .ok ("", _) => fs := fs.push (inputMalformed heathRel s!"{heathRel}: empty enunciation")
            | .ok (_, "") => fs := fs.push (inputMalformed heathRel s!"{heathRel}: no proof paragraph after the enunciation")
            | .ok (enun, hProof) =>
              let docNorm := Fidelity.norm doc
              if docNorm != enun then
                let diff := Fidelity.difference docNorm enun
                fs := fs.push { key := "doc_drift", msg := s!"I.{u.num} docstring differs from {heathRel}: {diff}" }
              match euclidProofWords lSrc sc pm with
              | .error err => fs := fs.push { key := "scan_lean", msg := s!"{leanRel}: proof body: {err}" }
              | .ok words =>
                let wordsNorm := Fidelity.norm words
                if wordsNorm != hProof then
                  let diff := Fidelity.difference wordsNorm hProof
                  fs := fs.push { key := "proof_drift", msg := s!"I.{u.num} proof comments differ from {heathRel}: {diff}" }

  for nc in f.nameChecks do
    if ownedProof.contains nc.rel then
      if !resolveInEnv f.envNames nc.extraNs nc.id && !nc.allowShortLocal then
        fs := fs.push { key := s!"name:{segSafe nc.rel}:{segSafe nc.id}", msg := s!"{nc.rel}:{nc.lineNo}: unresolved Lean name `{nc.id}`" }
  return CoreOut.ofLegacy fs

-- s5-smallest-e: `read_lean`, `read_heath` and `heath_parse` are gone; their cases are the implicit input causes.
private def e01Causes : Array String := #[
  "build", "env_audit", "name_gather", "scan_lean",
  "meta", "exists", "module", "doc_missing", "doc_drift", "proof_drift", "name"
]

def control : Control := {
  id := "E01"
  family := "edition"
  scope := "unit"
  control := "Heath's words are the Lean's: enunciation = main docstring; Euclid's sentences = the -- lines, in order"
  redWhen := "any difference"
  upstream := "heath text"
  release := "all"
  note := "Wrapped v1 agree fidelity check"
  edges := #[{
    id := "agree_fidelity"
    fromPats := #["text:u"]
    toPat := "proof:u"
    check := "agree_fidelity"
    status := .built
    order := 30
    note := "Enunciation = main theorem docstring; Euclid's sentences = -- lines in order; cited Lean names in PropNN.lean"
  }]
  routes := #[{
    check := "agree_fidelity"
    clean := "testdata/chain/clean"
    plant := "testdata/chain/bad-agree-fidelity"
    target := "proof:I.1"
    key := "proof_drift"
    keyPrefix := "proof_drift"
  }]
  inputs := #["Elements/BookI/PropNN.lean", "heath/I/NN.md"]
  causes := e01Causes
  legacyCauses := e01Causes
}

end V1.Controls.E01

/-! ## Adapter -/

namespace V1.Controls.E01

open V1.Chain
open V1.Controls

def facts (ctx : ChainCtx) (_u : BookIUnit) : Facts := {
  timedOutMods := ctx.timedOutMods
  failedBuildMods := ctx.failedBuildMods
  builtModules := ctx.builtModules
  envAuditTimedOut := ctx.envAuditTimedOut
  envAuditErr? := ctx.envAuditErr?
  nameGatherErrs := ctx.nameGatherErrs
  propMetaMap := ctx.propMetaMap
  nameChecks := ctx.nameChecks
  envNames := ctx.envNames
}

def checks : Array (String × EdgeCheckFn) := #[
  ("agree_fidelity", leanUnitAdapter core facts)
]

end V1.Controls.E01

namespace V1.Chain

def checkAgreeFidelity : EdgeCheckFn :=
  V1.Controls.leanUnitAdapter V1.Controls.E01.core V1.Controls.E01.facts

end V1.Chain
