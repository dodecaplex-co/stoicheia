import V1.Common
import V1.Agree
import V1.Controls.Core
import V1.Controls.Adapt

/-!
# E14: commentary and pages: every Lean name resolves

Owns two tier-`lean` unit edges:
- `page_names` (order 180)
- `commentary_names` (order 210)

Adapted from FIX6C `V1/Chain/Checks.lean` (`checkPageNames`, `checkCommentaryNames`), whose only name key is
`name:<file>:<id>`. Not verbatim since: a later step added the `deprecated` branch (`nameFinding?`, a name that resolves
only to a `@[deprecated]` declaration, `classifyInEnv`'s `.deprecatedOnly`), first keyed `deprecated:<file>:<id>`, with
its two plants under `testdata/chain/E14/` (S5 review E14 F2), and S5 added local symlink/FIFO-safe declared-input
reads (`readInput`, `input_*` causes) and timeout separation (`splitTimeouts`). `deprecated` is no FIX5 cause, so it is
not in `legacyCauses` and its keys meet `keyLint` (S5 r74 F1, step e14-keys): the anchor is the declaration the name
resolves to, `deprecated:<file>:<decl>` (`Elements.oldPoint` for both plants), or `hashAnchor decl` when `decl` holds
`:` or has no anchor form; the cited spelling and its line stay in `msg`. Step e14-r85 (S5 r85 F1-F3): an edge whose
canonical inputs give it no name to check (headings, whitespace or prose citing no Lean name) is `input_empty:<rel>`
for each of them that gives none, never a pass (`namelessInputs`); every early return keeps the timeouts the facts
already hold (`knownTimeouts`); and every key anchor taken from a cited name, a file or a gather error meets
`keyLintFor` (`segSafe`, `anchorSafe`), an ordinary one unchanged. Step e14-r90 (S5 r90 F2-F4): a canonical input
that holds only whitespace is `input_empty:<rel>` whatever its commentary partner is or cites (`blankText`,
`namelessInputs`); a cited name that begins `_root_.` (or `«_root_».`) is absolutely qualified, as in Lean: it resolves
as the full name after that prefix, never relative to a namespace, and is keyed as cited (`absoluteRest?` and both
probes' queries, `V1/Agree.lean`); and a production run gathers no name from under a `.v1-inputs/` folder (the
preflight's skip list, `gatherAllBookICommentaryChecks`, `V1/Chain/Context.lean`).
-/

namespace V1.Controls.E14

open V1.Chain
open V1.Controls

/-! ## Core -/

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

structure Facts where
  timedOutMods : Std.HashSet String
  failedBuildMods : Std.HashMap String String
  builtModules : Array String
  envAuditTimedOut : Bool
  envAuditErr? : Option String
  nameGatherErrs : Array String
  nameChecks : Array NameCheck
  envNames : Std.HashSet String
  deprecatedNames : Std.HashMap String String := {}

/-- Step e14-r85 (S5 r85 F3): a key segment of a FIX5 (legacy) cause, `name` or `name_gather`, taken from a cited name,
    a file or a gather error, is its tagged hash when it is empty or holds an empty colon segment or one equal to the
    control id `E14` (the two rules `keyLintFor` holds a legacy key to), so an unresolved `` `«bad::name»` `` never
    leaves a key the guard refuses; an ordinary one is itself, so no declared key moves. E01's, E03's and E16's
    `segSafe`. -/
private def segSafe (s : String) : String :=
  if s.isEmpty || (s.splitOn ":").any (fun seg => seg.isEmpty || seg == "E14") then hashAnchor s else s

/-- Step e14-r85 (S5 r85 F3): an anchor of the new cause `deprecated` (a file or the declaration a name resolves to),
    held to the whole grammar: itself when it holds no `:`, has an anchor form and is neither the control id nor a unit
    id (`keyLintFor`'s context rules); else its tagged hash. -/
private def anchorSafe (s : String) : String :=
  if s.contains ':' || (anchorForm? s).isNone || s == "E14" || isUnitId s then hashAnchor s else s

/-- An unresolved name is `name:<file>:<id>` (FIX5's key, legacy; each segment `segSafe`). A name that resolves only
    to a `@[deprecated]` declaration is `deprecated:<file>:<a>`, `a` the declaration it resolves to, or `hashAnchor`
    of it when it holds `:` or `anchorForm?` refuses it (`anchorSafe`, as the file is; a new cause: its keys meet
    `keyLint`; S5 r74 F1). -/
private def nameFinding? (f : Facts) (nc : NameCheck) : Option Finding :=
  match classifyInEnv f.envNames f.deprecatedNames nc.extraNs nc.id with
  | .live => none
  | .deprecatedOnly decl =>
    some {
      key := s!"deprecated:{anchorSafe nc.rel}:{anchorSafe decl}"
      msg := s!"{nc.rel}:{nc.lineNo}: Lean name `{nc.id}` resolves only to deprecated {decl}" }
  | .unresolved =>
    if nc.allowShortLocal then none else some {
      key := s!"name:{segSafe nc.rel}:{segSafe nc.id}"
      msg := s!"{nc.rel}:{nc.lineNo}: unresolved Lean name `{nc.id}`" }

/-- Step e14-r85 (S5 r85 F2): the timeouts the facts already hold for this unit (its module's build, the env probe),
    carried on every early return beside its finding, so a build red never discards a known timeout (E01's
    `knownTimeouts`). -/
private def knownTimeouts (f : Facts) (expectedMod : String) : Array StepTimeout := Id.run do
  let mut ts : Array StepTimeout := #[]
  if f.timedOutMods.contains expectedMod then
    ts := ts.push { step := "build", msg := s!"timeout: {expectedMod} build exceeded time limit" }
  if f.envAuditTimedOut then
    ts := ts.push { step := "env_audit", msg := "timeout: chain env probe exceeded time limit" }
  return ts

/-- Step e14-r90 (S5 r90 F2): text that holds only whitespace (Unicode White_Space, U+0009-U+000D, U+0020, U+0085,
    U+00A0, U+1680, U+2000-U+200A, U+2028, U+2029, U+202F, U+205F, U+3000) and byte-order marks (U+FEFF): it can cite
    no Lean name. -/
private def blankText (s : String) : Bool :=
  s.toList.all fun c =>
    let n := c.toNat
    (0x09 ≤ n && n ≤ 0x0D) || n == 0x20 || n == 0x85 || n == 0xA0 || n == 0x1680 || (0x2000 ≤ n && n ≤ 0x200A) ||
      n == 0x2028 || n == 0x2029 || n == 0x202F || n == 0x205F || n == 0x3000 || n == 0xFEFF

/-- Step e14-r85 (S5 r85 F1): an edge never passes having checked no name. `rels` are the edge's canonical inputs
    (`book/I/NN.md`; `mishnah/I/NN.md` and `reading/I/NN.md`); `allRead` says each was read, present and non-empty.
    When all were read and none of them has a `NameCheck` this edge checks (`owned`, which always holds them:
    `resolveNodeFiles` seeds a unit's canonical files), each that has no gather error of its own is `input_empty:<rel>`:
    it cites no Lean name (headings, whitespace or prose only), so nothing in it was resolved. When one commentary file
    cites names, the edge has checked them and its nameless partner is not red (the commentary is judged on the names
    it cites, as `fixes/e14-keys-test.lean` holds), unless that partner holds only whitespace: step e14-r90 (S5 r90
    F2), each input in `blank` (read, and `blankText`) is `input_empty:<rel>` whatever its partner is or cites, a
    missing or unreadable partner included (`allRead` false). Like the nameless rule and the names themselves, it is
    judged once the build and env checks pass (a zero-byte input is `readInput`'s finding, before them). -/
private def namelessInputs (f : Facts) (owned rels blank : Array String) (allRead : Bool := true) : Array Finding :=
  let named := fun (rel : String) => owned.contains rel && f.nameChecks.any (·.rel == rel)
  let judgeNameless := allRead && !rels.any named
  rels.filterMap fun rel =>
    if !(hasNameGatherErrFor f.nameGatherErrs #[rel]).isEmpty then none
    else if blank.contains rel then some (inputEmpty rel s!"{rel}: holds only whitespace, so it cites no Lean name")
    else if judgeNameless then some (inputEmpty rel s!"{rel}: cites no Lean name, so no name in it was resolved")
    else none

def pageNamesCore (inp : CoreIn) (f : Facts) (u : BookIUnit) : IO CoreOut := do
  let nn := pad2 u.num
  let pageRel := s!"book/I/{nn}.md"
  let expectedMod := unitExpectedMod u
  let mut blank : Array String := #[]
  match ← readInput inp pageRel with
  | .error err =>
    let mut fs := #[err]
    if f.timedOutMods.contains expectedMod then
      fs := fs.push { key := s!"timeout:build:{expectedMod}", msg := s!"timeout: {expectedMod} build exceeded time limit" }
    if f.envAuditTimedOut then
      fs := fs.push { key := "timeout:env_audit", msg := "timeout: chain env probe exceeded time limit" }
    return splitTimeouts fs
  | .ok txt => if blankText txt then blank := blank.push pageRel
  if f.timedOutMods.contains expectedMod then
    return { timeouts := knownTimeouts f expectedMod }
  if let some modErr := f.failedBuildMods[expectedMod]? then
    return {
      findings := #[{ key := s!"build:{expectedMod}", msg := s!"{expectedMod} build failed: {clipStr (trimStr modErr) 80}" }]
      timeouts := knownTimeouts f expectedMod
    }
  if !f.builtModules.contains expectedMod then
    return {
      findings := #[{ key := s!"build:{expectedMod}", msg := s!"{expectedMod} did not build" }]
      timeouts := knownTimeouts f expectedMod
    }
  if f.envAuditTimedOut then
    return CoreOut.ofTimeout "env_audit" "timeout: chain env probe exceeded time limit"
  if let some ae := f.envAuditErr? then
    return CoreOut.ofFindings #[{ key := "env_audit", msg := ae }]

  let owned := inp.nodeFiles.getD s!"page:{u.short}" #[pageRel]
  let mut fs : Array Finding := namelessInputs f owned #[pageRel] blank
  for err in hasNameGatherErrFor f.nameGatherErrs owned do
    fs := fs.push { key := s!"name_gather:{segSafe err}", msg := err }
  for nc in f.nameChecks do
    if owned.contains nc.rel then
      if let some finding := nameFinding? f nc then fs := fs.push finding
  return splitTimeouts fs

def commentaryNamesCore (inp : CoreIn) (f : Facts) (u : BookIUnit) : IO CoreOut := do
  let nn := pad2 u.num
  let mishRel := s!"mishnah/I/{nn}.md"
  let readRel := s!"reading/I/{nn}.md"
  let expectedMod := unitExpectedMod u
  let mut fs : Array Finding := #[]
  let mut blank : Array String := #[]
  for rel in #[mishRel, readRel] do
    match ← readInput inp rel with
    | .error err => fs := fs.push err
    | .ok txt => if blankText txt then blank := blank.push rel
  if f.timedOutMods.contains expectedMod then
    return { findings := fs, timeouts := knownTimeouts f expectedMod }
  if let some modErr := f.failedBuildMods[expectedMod]? then
    return {
      findings := fs.push { key := s!"build:{expectedMod}", msg := s!"{expectedMod} build failed: {clipStr (trimStr modErr) 80}" }
      timeouts := knownTimeouts f expectedMod
    }
  if !f.builtModules.contains expectedMod then
    return {
      findings := fs.push { key := s!"build:{expectedMod}", msg := s!"{expectedMod} did not build" }
      timeouts := knownTimeouts f expectedMod
    }
  if f.envAuditTimedOut then
    return splitTimeouts (fs.push { key := "timeout:env_audit", msg := "timeout: chain env probe exceeded time limit" })
  if let some ae := f.envAuditErr? then
    return CoreOut.ofFindings (fs.push { key := "env_audit", msg := ae })

  let owned := inp.nodeFiles.getD s!"commentary:{u.short}" #[mishRel, readRel]
  -- r85 F1: the nameless rule only when both declared files were read (an unread one is already its own input
  -- finding); r90 F2: a read one that holds only whitespace is `input_empty` whatever its partner is or cites.
  fs := fs ++ namelessInputs f owned #[mishRel, readRel] blank fs.isEmpty
  for err in hasNameGatherErrFor f.nameGatherErrs owned do
    fs := fs.push { key := s!"name_gather:{segSafe err}", msg := err }
  for nc in f.nameChecks do
    if owned.contains nc.rel then
      if let some finding := nameFinding? f nc then fs := fs.push finding
  return splitTimeouts fs

private def e14Causes : Array String := #[
  "missing_page", "missing_mishnah", "missing_reading", "build", "env_audit", "name_gather", "name", "deprecated"
]

/-- Every cause but `deprecated`, legacy as before this step (the causes of the check E1 moved from FIX6C, whose keys
    keep their form). `deprecated` is new, so its keys meet `keyLint` (S5 r74 F1). -/
private def e14LegacyCauses : Array String := #[
  "missing_page", "missing_mishnah", "missing_reading", "build", "env_audit", "name_gather", "name"
]

def control : Control := {
  id := "E14"
  family := "edition"
  scope := "unit"
  control := "Commentary and pages: every Lean name resolves"
  redWhen := "an unresolved name"
  upstream := "E04"
  release := "all"
  note := "Wrapped v1 agree name resolution across commentary and pages"
  edges := #[
    { id := "page_names", fromPats := #["proof:u"], toPat := "page:u", check := "page_names",
      status := .built, order := 180,
      note := "Every Lean name cited in book/I/NN.md resolves in the built environment" },
    { id := "commentary_names", fromPats := #["proof:u", "text:u"], toPat := "commentary:u",
      check := "commentary_names", status := .built, order := 210,
      note := "Every Lean name cited in mishnah/I/NN.md and reading/I/NN.md resolves in the built environment" }
  ]
  routes := #[
    { check := "commentary_names", clean := "testdata/chain/clean", plant := "testdata/chain/bad-commentary-names",
      target := "commentary:I.1", key := "name:mishnah/I/01.md:Prop1.nonexistent", keyPrefix := "name:" },
    { check := "page_names", clean := "testdata/chain/clean", plant := "testdata/chain/bad-page-names",
      target := "page:I.1", key := "name:book/I/01.md:Prop1.nonexistent", keyPrefix := "name:" }
  ]
  inputs := #["book/I/NN.md", "mishnah/I/NN.md", "reading/I/NN.md"]
  plants := #[
    { check := "page_names", fixture := "testdata/chain/E14/plant-page-deprecated",
      target := "page:I.1", key := "deprecated:book/I/01.md:Elements.oldPoint" },
    { check := "commentary_names", fixture := "testdata/chain/E14/plant-commentary-deprecated",
      target := "commentary:I.1", key := "deprecated:mishnah/I/01.md:Elements.oldPoint" }
  ]
  causes := e14Causes
  legacyCauses := e14LegacyCauses
}

end V1.Controls.E14

/-! ## Adapter -/

namespace V1.Controls.E14

open V1.Chain
open V1.Controls

def facts (ctx : ChainCtx) (_u : BookIUnit) : Facts := {
  timedOutMods := ctx.timedOutMods
  failedBuildMods := ctx.failedBuildMods
  builtModules := ctx.builtModules
  envAuditTimedOut := ctx.envAuditTimedOut
  envAuditErr? := ctx.envAuditErr?
  nameGatherErrs := ctx.nameGatherErrs
  nameChecks := ctx.nameChecks
  envNames := ctx.envNames
  deprecatedNames := ctx.deprecatedNames
}

def checks : Array (String × EdgeCheckFn) := #[
  ("page_names", leanUnitAdapter pageNamesCore facts),
  ("commentary_names", leanUnitAdapter commentaryNamesCore facts)
]

end V1.Controls.E14

namespace V1.Chain

def checkPageNames : EdgeCheckFn :=
  V1.Controls.leanUnitAdapter V1.Controls.E14.pageNamesCore V1.Controls.E14.facts

def checkCommentaryNames : EdgeCheckFn :=
  V1.Controls.leanUnitAdapter V1.Controls.E14.commentaryNamesCore V1.Controls.E14.facts

end V1.Chain
