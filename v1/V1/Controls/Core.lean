import V1.Common
import V1.Reads
import V1.Agree
import V1.Chain.Types
import V1.Chain.Inputs

/-!
# The control interface (E1; GF-01, `release/e1v2/INTERFACE.md`)

Every control is one file, `V1/Controls/<ID>.lean` (the id without its dash: `A-41` is `A41.lean`), holding:

1. a **core**: it reads the tree and the inputs it declares, through `CoreIn` (and, tier lean, its own `Facts`), and
   returns `CoreOut`. It never sees `ChainCtx`, `ConcreteEdge` or `EdgeResult`, so a change to the engine moves
   adapters, never cores;
2. a **few-line adapter** below the line `/-! ## Adapter -/` (tier lean only: a tier-file check's edge function is
   made from its core by `V1/Controls/All.lean`, hole 3);
3. its **metadata** (`Control`): the edges it owns, its PRESENT proof (routes), its other plants, its inputs and the
   causes it may emit. `chain/CONTROLS.toml` and `chain/LINKS.toml` are generated from these records.

This module is the frozen layer: it changes only by a reviewed interface change, never inside a control's job.
-/

namespace V1.Controls

open V1.Chain

/-! ## 1. What a core returns -/

/-- An external step that ran out of time. A timeout is its own outcome, never a finding (BUILD-RULES 6). -/
structure StepTimeout where
  step : String
  msg : String
  deriving Repr, BEq, Inhabited

/-- A core's result: its findings and its timeouts, carried together. A timeout never erases a finding, never reads
    as a pass, and never turns a present control absent (FIX4 C, FIX5 A.2). -/
structure CoreOut where
  findings : Array Finding := #[]
  timeouts : Array StepTimeout := #[]
  deriving Repr, BEq, Inhabited

inductive Verdict where
  | pass
  | fail
  | timeout
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Any finding is a fail; otherwise any timeout is a timeout; otherwise a pass. -/
def CoreOut.verdict (o : CoreOut) : Verdict :=
  if !o.findings.isEmpty then .fail
  else if !o.timeouts.isEmpty then .timeout
  else .pass

def CoreOut.ofFindings (fs : Array Finding) : CoreOut := { findings := fs }

def CoreOut.ofTimeout (step msg : String) : CoreOut := { timeouts := #[{ step, msg }] }

def CoreOut.append (a b : CoreOut) : CoreOut :=
  { findings := a.findings ++ b.findings, timeouts := a.timeouts ++ b.timeouts }

instance : Append CoreOut := ⟨CoreOut.append⟩

private def legacyTimeoutStep (k : String) : String :=
  let rest := if k.startsWith "timeout:" then String.ofList (k.toList.drop 8) else k
  match rest.splitOn ":" with
  | s :: _ => if s.isEmpty then "step" else s
  | [] => "step"

/-- Bridge for a check moved verbatim in E1, whose body still builds one `Array Finding` in which a finding keyed
    `timeout:<step>` meant a timeout (FIX6C `Checks.lean` `toEdgeResult`). Through `Adapt.toEdgeResult` it gives the
    same `EdgeResult` as the old `toEdgeResult fs` (E1: no behaviour change): with any other finding, the whole array
    stays the failure, its `timeout:` entries included, in order (FIX6C keeps a timeout beside a red); with only
    `timeout:` entries, the first is the timeout. New cores use `ofTimeout`. -/
def CoreOut.ofLegacy (fs : Array Finding) : CoreOut :=
  if fs.any (fun f => !f.key.startsWith "timeout:") then { findings := fs }
  else { timeouts := fs.map fun f => { step := legacyTimeoutStep f.key, msg := f.msg } }

/-! ## 2. Finding keys (INTERFACE part 4; hole 12)

A key is `<cause>[:<anchor>...]`: the cause first, from the closed list the control declares (`Control.causes`), or
one of the four input causes, which are implicit. The chain knows the control (the edge's owner) and the node (the
edge's target), so neither is written into the key. Each anchor has one of the forms `anchorForm?` names; a position,
a count or a line number goes in `msg`. A check E1 moves keeps its FIX5 keys: its control lists their causes in
`legacyCauses` (`keyLintFor`). -/

def mkKey (cause : String) (anchors : List String := []) : String :=
  String.intercalate ":" (cause :: anchors)

/-- The tagged hash anchor of a text: `h` and the first `n` (8 to 64) hex digits of its SHA-256. -/
def hashAnchor (text : String) (n : Nat := 12) : String :=
  "h" ++ String.ofList ((Base.Sha256.digest text.toUTF8).toList.take (max 8 (min n 64)))

/-- The fail-closed causes every control uses for its declared inputs (BUILD-RULES 1, 2). Implicit: a control never
    lists them in `causes`. The anchor is the tree-relative path, `policy/<rel>` or `evidence/<rel>`, or the flag. -/
def inputCauses : Array String := #["input_missing", "input_unreadable", "input_malformed", "input_empty"]

/-- A route must fail for its own reason, never a failed prerequisite. Keep FIX5's distinctions, including
    `unit` versus E17's semantic `unit:<diagnostic>`. Additional input plants may assert these keys. -/
def isPrerequisiteFindingKey (k : String) : Bool :=
  inputCauses.contains ((k.splitOn ":").headD k) ||
  k == "build" || k.startsWith "build:" || k == "timeout" || k.startsWith "timeout:" ||
  k == "env_audit" || k == "elab" || k == "meta" || k == "meta_exclusive" ||
  k == "scan" || k == "scan_lean" || k == "scan_lemma" ||
  k == "toml" || k == "overlap_toml" || k == "lock" || k == "unit" ||
  k == "unknown_check" || k == "facts_build" || k == "facts_fail" || k.startsWith "blocked:" ||
  k == "read" || k.startsWith "read:" || k == "read_lean" || k == "read_rec" ||
  k == "read_lemma" || k.startsWith "protocol:"

def inputMissing (anchor msg : String) : Finding := { key := mkKey "input_missing" [anchor], msg }
def inputUnreadable (anchor msg : String) : Finding := { key := mkKey "input_unreadable" [anchor], msg }
def inputMalformed (anchor msg : String) : Finding := { key := mkKey "input_malformed" [anchor], msg }
def inputEmpty (anchor msg : String) : Finding := { key := mkKey "input_empty" [anchor], msg }

private def isLowerAscii (c : Char) : Bool := 'a' ≤ c && c ≤ 'z'
private def isUpperAscii (c : Char) : Bool := 'A' ≤ c && c ≤ 'Z'
private def isHexLower (c : Char) : Bool := c.isDigit || ('a' ≤ c && c ≤ 'f')
private def allDigits (s : String) : Bool := !s.isEmpty && s.toList.all Char.isDigit

def isCauseName (s : String) : Bool :=
  match s.toList with
  | c :: rest => isLowerAscii c && rest.all fun ch => isLowerAscii ch || ch.isDigit || ch == '_'
  | [] => false

/-- A unit id: `I.<n>`. -/
def isUnitId (s : String) : Bool :=
  s.startsWith "I." && allDigits (String.ofList (s.toList.drop 2))

/-- The form of an anchor segment, or `none` when it has none (INTERFACE part 4's table). -/
def anchorForm? (s : String) : Option String :=
  let cs := s.toList
  if s.isEmpty || cs.any Char.isWhitespace then none
  else if cs.contains '/' then some "path"
  else if s.startsWith "--" && cs.length > 2 &&
      (cs.drop 2).all (fun c => isLowerAscii c || c.isDigit || c == '-') then some "flag"
  else if isUnitId s then some "unit"
  else if isUpperAscii cs.head! then some "name"
  else if cs.head! == 's' && allDigits (String.ofList (cs.drop 1)) then some "sentence"
  else if cs.head! == 'v' &&
      (match (String.ofList (cs.drop 1)).splitOn "p" with
       | [a, b] => allDigits a && allDigits b
       | _ => false) then some "page"
  else if cs.head! == 'h' && cs.length >= 9 && cs.length <= 65 && (cs.drop 1).all isHexLower then some "hash"
  else if isLowerAscii cs.head! &&
      cs.all (fun c => isLowerAscii c || c.isDigit || c == '_' || c == '.' || c == '-') &&
      !(cs.getLast!.isDigit) then some "word"
  else none

/-- The grammar of a key (hole 12): a cause, then anchors each of a form `anchorForm?` names. `none` when well
    formed. Context-free: `keyLintFor` adds the control's id, its target unit and its legacy causes. -/
def keyLint (k : String) : Option String := Id.run do
  if k.isEmpty then return some "empty key"
  let segs := k.splitOn ":"
  let cause := segs.headD ""
  if !isCauseName cause then return some s!"cause '{cause}' is not [a-z][a-z0-9_]*"
  for s in segs.drop 1 do
    if s.isEmpty then return some s!"empty segment in '{k}'"
    if (anchorForm? s).isNone then
      return some s!"anchor '{s}' in '{k}' has no anchor form (path, flag, unit, Name, word not ending in a digit, sN, vNpM, h<hex>); a position, count or line goes in msg"
  return none

/-- The cause of a key (its first segment). -/
def keyCause (k : String) : String := (k.splitOn ":").headD k

/-! ## 3. What a core reads (INTERFACE part 8; holes 2, 6 and 14)

`InputOpts` (the flags as given) and `resolveOutsideInputs` (the one resolver of the inputs from outside the tree) are
in `V1/Chain/Inputs.lean`. -/

/-- One control of this run's controls report, as a core reads it (`CoreIn.run?`; gofaster8 b40run, the interface
    change B-40's spec part 3 asks for: "the controls report of this run and the chain's edge results"): the control's
    id, its PRESENT proof in this run (`presence`: `PRESENT`, `ABSENT` or `UNRUN`, the report's status) and `verdict`,
    the colour in this run of the edges its routes check (`GREEN`, `RED` or `UNRUN`; `V1.Chain.runEdgeColour`). Only
    the engine makes it (`V1.Chain.runControlsOf`). -/
structure RunControl where
  id : String
  presence : String
  verdict : String
  deriving Repr, BEq, Inhabited

/-- Everything a core may read. Built by `CoreIn.load` (file level, no `lake`) and by `buildChainCtx`
    (`ChainCtx.inputs`), with the same producers. -/
structure CoreIn where
  /-- The tree under judgement. The checker's own folder and work folders are not part of it. -/
  tree : System.FilePath
  /-- Book I's units, from `units/units.json`. -/
  units : Array BookIUnit
  /-- Each node's own files (tree-relative), and each file's owners: the same maps the chain digests. -/
  nodeFiles : Std.HashMap String (Array String)
  fileToNodes : Std.HashMap String (Array String)
  /-- `--heath`: Heath's page text, `vol<N>/p<NNN>.txt` (`round8/heath-1908-text/`). `dir? = none`: not given. -/
  heath : HeathTextStore
  /-- `--evidence`: the evidence packet (`reads/`, `release/`, `process/`, the rest). Never inside the judged tree. -/
  evidence? : Option System.FilePath
  /-- `--policy`: the owner-ruled policy (`AUTHORITY.toml` and the tables specs name). Never inside the judged tree. -/
  policy? : Option System.FilePath
  /-- `--at`: the evaluation time (RFC 3339 with offset; checked by the resolver). A core never reads the clock. -/
  at? : Option String
  /-- `--release`: the release being judged (`v1`): the flag, else (fixture) `flags.toml`, else `v1`. -/
  release : String
  timeoutMs? : Option Nat
  stepTimeouts : StepTimeouts
  /-- E1 (hole 6): a one-unit fixture run (`v1 control`, `chainTreeFixture`); false in production. -/
  fixtureMode : Bool := false
  /-- E1 (hole 6): E17's producer, `checkUnitsOwnership tree (!fixtureMode)`. -/
  unitErrs : Array String := #[]
  /-- E1 (hole 6): X05's producer, `parseOverlapsCatalogue tree`. -/
  overlapHeadingOk : Bool := false
  overlapRows : Array OverlapRow := #[]
  overlapParseErrs : Array OverlapParseError := #[]
  /-- gofaster8 b40run: this run's controls report, one `RunControl` per control, for the edges that judge with it
      (`V1.Chain.runReportEdgeIds`: B-40's `deferrals`). `none` by default, in every run that is not a release run, and
      for every other edge: a release run (`V1.Chain.evaluateRelease`) sets it for those edges alone, made from its
      controls report and the results of every other edge but `release_gate`, which have run by then
      (`V1.Chain.evaluateEdgesGateLast`). Neither `CoreIn.load` nor `CoreIn.assemble` sets it. -/
  run? : Option (Array RunControl) := none
  deriving Inhabited

/-- Assemble a `CoreIn` from the file-level producers' results (shared by `CoreIn.load` and `buildChainCtx`). -/
def CoreIn.assemble (tree : System.FilePath) (units : Array BookIUnit)
    (nodeFiles fileToNodes : Std.HashMap String (Array String)) (heath : HeathTextStore) (oi : OutsideInputs)
    (unitErrs : Array String) (overlapHeadingOk : Bool) (overlapRows : Array OverlapRow)
    (overlapParseErrs : Array OverlapParseError) (timeoutMs? : Option Nat) (stepTimeouts : StepTimeouts) : CoreIn :=
  { tree, units, nodeFiles, fileToNodes, heath, evidence? := oi.evidence?, policy? := oi.policy?, at? := oi.at?,
    release := oi.release, timeoutMs?, stepTimeouts, fixtureMode := oi.fixtureMode, unitErrs, overlapHeadingOk,
    overlapRows, overlapParseErrs }

/-- Load a tree's inputs at file level. An error here is the whole run's bad input (exit 2), as today. The inputs from
    outside the tree are resolved first (`resolveOutsideInputs`), so a refused input fails before anything is read. -/
def CoreIn.load (tree : System.FilePath) (o : InputOpts := {}) : IO (Except String CoreIn) := do
  if !(← isPathDir tree) then return .error s!"not a directory: {tree}"
  let oi ← match ← resolveOutsideInputs tree o with
    | .ok x => pure x
    | .error e => return .error e
  let units ← match ← loadBookIUnits tree (!o.fixtureMode) with
    | .ok us => pure us
    | .error e => return .error e
  let heath ← match ← loadHeathTextStore tree oi.heathDir? with
    | .ok hs => pure hs
    | .error e => return .error e
  let (nodeFiles, fileToNodes) ← resolveNodeFiles tree units
  let (unitErrs, _) ← checkUnitsOwnership tree (!o.fixtureMode)
  let (overlapHeadingOk, overlapRows, overlapParseErrs) ← parseOverlapsCatalogue tree
  return .ok (CoreIn.assemble tree units nodeFiles fileToNodes heath oi unitErrs overlapHeadingOk overlapRows
    overlapParseErrs o.timeoutMs? o.stepTimeouts)

/-- Read a tree-relative file a core declared, fail closed: an absent file is `input_missing:<rel>`, an unreadable
    one `input_unreadable:<rel>`. -/
def CoreIn.readDeclared (inp : CoreIn) (rel : String) : IO (Except Finding String) := do
  let p := inp.tree / rel
  if !(← isRegularFile p) then return .error (inputMissing rel s!"missing {rel}")
  match ← readUtf8File p with
  | .ok s => return .ok s
  | .error e => return .error (inputUnreadable rel s!"{rel}: {e}")

/-! ## 4. The authority table (`<policy>/AUTHORITY.toml`, schema `stoicheia.authority/1`; hole 4)

The whole schema (anything else is `input_malformed:policy/AUTHORITY.toml`): top level `schema` and `[[ruling]]`
only; per ruling `id` (`[A-Za-z0-9][A-Za-z0-9._-]*`, unique), `status` (`in-force`, `superseded`, `retired`), `at`
(RFC 3339 with seconds and offset), `grants` (default `[]`; each `<kind>:<target>[:<more>]`, two or more non-empty
segments, no whitespace, kind `[a-z][a-z0-9_-]*`, no repeats), `retires` (default `[]`; each the id of another ruling
in the file or a grant another ruling in the file lists; never its own id; no repeats). It holds ids and grants,
never the owner's words, and changes only on the owner's word for each row. A ruling counts from its `at`: the
evaluation time is `--at` (NOTES item 1). -/

def authoritySchema : String := "stoicheia.authority/1"

structure AuthorityRow where
  id : String
  status : String
  atTime : String
  atInstant : Instant
  grants : Array String
  retires : Array String
  deriving Repr, BEq, Inhabited

structure AuthorityTable where
  rows : Array AuthorityRow
  /-- The evaluation time (`--at`), set by `CoreIn.authority`. `none`: nothing is granted. -/
  evalAt? : Option Instant := none
  deriving Repr, Inhabited

private def strList? (v? : Option Base.Value) : Option (Array String) :=
  match v? with
  | none => some #[]
  | some v => do
    let xs ← valList? v
    xs.mapM valStr?

private def isRulingId (s : String) : Bool :=
  match s.toList with
  | c :: rest => (c.isAlphanum) && rest.all fun ch => ch.isAlphanum || ch == '.' || ch == '_' || ch == '-'
  | [] => false

/-- A grant: `<kind>:<target>[:<more>]`, two or more non-empty segments, no whitespace, kind `[a-z][a-z0-9_-]*`. -/
def isGrantForm (g : String) : Bool :=
  let segs := g.splitOn ":"
  segs.length >= 2 && segs.all (!·.isEmpty) && !(g.toList.any Char.isWhitespace) &&
    (match (segs.headD "").toList with
     | c :: rest => isLowerAscii c && rest.all fun ch => isLowerAscii ch || ch.isDigit || ch == '_' || ch == '-'
     | [] => false)

private def noRepeats (xs : Array String) : Bool := Id.run do
  let mut seen : Std.HashSet String := {}
  for x in xs do
    if seen.contains x then return false
    seen := seen.insert x
  return true

def parseAuthorityToml (txt : String) : Except String AuthorityTable := do
  let doc ← parseTomlStr txt
  let some top := valDict? doc | throw "not a TOML table"
  for (k, _) in top do
    if k != "schema" && k != "ruling" then throw s!"unknown top-level key '{k}'"
  let schema := (valFieldStr? doc "schema").getD ""
  if schema != authoritySchema then
    throw s!"schema '{schema}', expected '{authoritySchema}'"
  let some rows := valField? doc "ruling" >>= valList?
    | throw "missing [[ruling]] array"
  if rows.isEmpty then throw "empty [[ruling]] array"
  let mut out : Array AuthorityRow := #[]
  let mut seen : Std.HashSet String := {}
  for rv in rows do
    let some fields := valDict? rv | throw "a ruling is not a table"
    for (k, _) in fields do
      if !(#["id", "status", "at", "grants", "retires"].contains k) then throw s!"a ruling has unknown key '{k}'"
    let some id := valFieldStr? rv "id" | throw "a ruling has no string 'id'"
    if !isRulingId id then throw s!"ruling id '{id}' is not [A-Za-z0-9][A-Za-z0-9._-]*"
    if seen.contains id then throw s!"duplicate ruling id '{id}'"
    seen := seen.insert id
    let some status := valFieldStr? rv "status" | throw s!"{id}: no string 'status'"
    if !(#["in-force", "superseded", "retired"].contains status) then throw s!"{id}: status '{status}'"
    let some atTime := valFieldStr? rv "at" | throw s!"{id}: no string 'at'"
    let some atInstant := parseRfc3339 atTime | throw s!"{id}: at '{atTime}' is not RFC 3339 with seconds and an offset"
    let some grants := strList? (valField? rv "grants") | throw s!"{id}: 'grants' is not a list of strings"
    for g in grants do
      if !isGrantForm g then throw s!"{id}: grant '{g}' is not <kind>:<target>[:<more>]"
    if !noRepeats grants then throw s!"{id}: a grant is listed twice"
    let some retires := strList? (valField? rv "retires") | throw s!"{id}: 'retires' is not a list of strings"
    if !noRepeats retires then throw s!"{id}: a retirement is listed twice"
    out := out.push { id, status, atTime, atInstant, grants, retires }
  for r in out do
    for x in r.retires do
      if x == r.id then throw s!"{r.id}: retires itself"
      let isRuling := out.any fun o => o.id == x && o.id != r.id
      let isGrant := out.any fun o => o.id != r.id && o.grants.contains x
      if !(isRuling || isGrant) then
        throw s!"{r.id}: retires '{x}', which is neither another ruling's id nor another ruling's grant in this file"
  return { rows := out }

/-- Load `<policy>/AUTHORITY.toml` at the evaluation time `--at`, fail closed, as the finding the reading check emits. -/
def CoreIn.authority (inp : CoreIn) : IO (Except Finding AuthorityTable) := do
  let some pd := inp.policy?
    | return .error (inputMissing "--policy" "no policy directory (pass --policy DIR)")
  let p := pd / "AUTHORITY.toml"
  let anchor := "policy/AUTHORITY.toml"
  if !(← isRegularFile p) then return .error (inputMissing anchor s!"missing {anchor}")
  let txt ← match ← readUtf8File p with
    | .error e => return .error (inputUnreadable anchor e)
    | .ok txt => pure txt
  let t ← match parseAuthorityToml txt with
    | .ok t => pure t
    | .error e => return .error (inputMalformed anchor s!"{anchor}: {e}")
  let some atS := inp.at?
    | return .error (inputMissing "--at" "no evaluation time (pass --at ISO): a ruling counts only from its time")
  let some now := parseRfc3339 atS
    | return .error (inputMalformed "--at" s!"--at '{atS}' is not RFC 3339 with an offset")
  return .ok { t with evalAt? := some now }

/-- The in-force rulings granting `grant` at the evaluation time, in file order: a ruling counts from its `at`, and
    not when an in-force ruling dated at or before the evaluation time retires it or the grant. -/
def AuthorityTable.grants (t : AuthorityTable) (grant : String) : Array String := Id.run do
  let some now := t.evalAt? | return #[]
  let live := t.rows.filter fun r => r.status == "in-force" && r.atInstant.le now
  let retired : Array String := live.foldl (fun acc r => acc ++ r.retires) #[]
  let mut out : Array String := #[]
  for r in live do
    if r.grants.contains grant && !retired.contains grant && !retired.contains r.id then
      out := out.push r.id
  return out

/-! ## 5. A control's metadata (generates `chain/CONTROLS.toml` and `chain/LINKS.toml`) -/

/-- Per check. `file`: its core reads files only; the harness runs it on a fixture without `lake`. `lean`: its core
    needs the Lean step's facts (build, probe, kernel); the harness builds the fixture (`v1 chain --controls`). -/
inductive Tier where
  | file
  | lean
  deriving Repr, BEq, DecidableEq, Inhabited

def Tier.label : Tier → String
  | .file => "file"
  | .lean => "lean"

/-- One `[[edge]]` of `chain/LINKS.toml`. `order` is the edge's place in the generated map: the engine names the first
    failing in-edge of a node as its cause, so order is behaviour. E1 keeps today's order (10, 20, ... 300); a new
    edge takes the next free number above 300 unless its spec says otherwise. -/
structure EdgeDecl where
  id : String
  fromPats : Array String
  toPat : String
  check : String
  status : EdgeStatus
  note : String := ""
  order : Nat
  deriving Repr, Inhabited

/-- One route of the PRESENT proof (a `[[control.route]]`, or the flat fields of a one-route control). Paths are
    relative to the checker's folder `v1/`. -/
structure RouteDecl where
  check : String
  clean : String
  plant : String
  target : String
  key : String
  keyPrefix : String := ""
  deriving Repr, Inhabited

/-- Any further plant: a fail-closed case, or a second reason. Each must be red on `target` with exactly `key`. -/
structure PlantDecl where
  check : String
  fixture : String
  target : String
  key : String
  deriving Repr, Inhabited

/-- A tier-file core, by scope. -/
inductive FileCore where
  | unit (run : CoreIn → BookIUnit → IO CoreOut)
  | global (run : CoreIn → IO CoreOut)

instance : Inhabited FileCore := ⟨.global fun _ => pure {}⟩

/-- A byte-comparison exemption belongs to one registered check and one declared tree input.
    The harness validates it on that check's clean fixtures before skipping its plant insertion. -/
structure ComparedInput where
  check : String
  input : String
  deriving Repr, BEq, Inhabited

/-- Canonical relative tree text paths only; the harness writes exclusively inside its scratch copy. -/
def isTreeTextInput (p : String) : Bool :=
  !p.isEmpty && !(System.FilePath.mk p).isAbsolute && !p.startsWith "--" &&
  !(p.toList.contains '\\') &&
  (p.splitOn "/").all (fun s => !s.isEmpty && s != "." && s != "..") &&
  (p.endsWith ".md" || p.endsWith ".toml" || p.endsWith ".lean")

structure Control where
  id : String
  family : String
  scope : String
  control : String
  redWhen : String
  upstream : String
  release : String
  note : String := ""
  /-- The edges this file owns (every edge of the map is owned by exactly one file). -/
  edges : Array EdgeDecl := #[]
  /-- The PRESENT proof. Empty: the control is ABSENT (`note` says why). -/
  routes : Array RouteDecl := #[]
  plants : Array PlantDecl := #[]
  /-- What the core reads: tree paths (with `NN` for the unit), `--heath`, `--evidence:<sub>`, `--policy:<file>`, `--at`. -/
  inputs : Array String := #[]
  /-- The closed list of causes its findings may start with. The four input causes are implicit: never list them. -/
  causes : Array String := #[]
  /-- E1 (hole 12): the causes of keys a moved check keeps from FIX5 (held only to: no empty segment, no segment equal
      to the control id), each also in `causes`; or `"*"`: every key of this control is a FIX5 key (a moved check whose
      keys do not start with a fixed cause). New causes are never legacy. -/
  legacyCauses : Array String := #[]
  /-- Each tier-file check's core, by check name. A check with no entry here is tier `lean`. The edge function of a
      tier-file check is made from this core (`V1/Controls/All.lean`, hole 3); the file writes no `checks` for it. -/
  cores : Array (String × FileCore) := #[]
  /-- E1 v2 (B-107, L6): the registry rows this control folds in (`REGISTRY.toml` ids, e.g. `A-99`). Emitted as
      `folds = [...]` when not empty. A row is folded by at most one control; never the control's own id. -/
  folds : Array String := #[]
  /-- Byte-comparison exemptions, scoped by check and input. Each input is also in `inputs`.
      Before granting one, the harness requires that check to detect independent prefix/suffix changes of the
      clean view with an own-cause, file-and-content-anchored key, and its removal with input_missing.
      This is bounded behavioural evidence; content-derived anchors still require source review. -/
  compared : Array ComparedInput := #[]
  /-- E1 v2 (L6, the process controls' parity with their Python): `v1 control run ID TREE --legacy-lines` prints each
      finding's `msg` verbatim, then this line, in the old program's words. A parity aid only; never a verdict. -/
  legacySummary? : Option (CoreIn → CoreOut → IO String) := none
  deriving Inhabited

def Control.coreFor? (c : Control) (check : String) : Option FileCore :=
  (c.cores.find? (·.1 == check)).map (·.2)

/-- Tier is a property of each check: `file` when the control gives it a core, else `lean`. -/
def Control.tierOf (c : Control) (check : String) : Tier :=
  if (c.coreFor? check).isSome then .file else .lean

/-- Every route and plant of the control is tier `file`: its whole PRESENT proof runs without `lake`. -/
def Control.allFile (c : Control) : Bool :=
  !c.routes.isEmpty && c.routes.all (fun r => c.tierOf r.check == .file) &&
    c.plants.all (fun p => c.tierOf p.check == .file)

/-- The unit a target node names (`commentary:I.1` → `I.1`, `read:I.1:claude` → `I.1`), if any. -/
def targetUnit? (target : String) : Option String :=
  (target.splitOn ":").find? isUnitId

/-- The key guard with its context (hole 12): the control's declared causes (the input causes implicit), never the
    control's id, never the edge's own target unit (a referenced other unit is an anchor), and the grammar of
    `keyLint`, except for a legacy cause (`legacyCauses`), whose FIX5 key keeps its form. -/
def keyLintFor (c : Control) (target : String) (k : String) : Option String := Id.run do
  if k.isEmpty then return some "empty key"
  let segs := k.splitOn ":"
  let cause := segs.headD ""
  if segs.any (· == c.id) then return some s!"key '{k}' names the control id {c.id}"
  if (segs.drop 1).any (·.isEmpty) then return some s!"empty segment in '{k}'"
  -- `legacyCauses` holding "*": every key of this control is a FIX5 key (a moved check whose keys do not start with a
  -- fixed cause, e.g. a path); held only to the two rules above.
  if c.legacyCauses.contains "*" then return none
  if !(c.causes.contains cause || inputCauses.contains cause) then
    return some s!"cause '{cause}' is not declared by {c.id}"
  if c.legacyCauses.contains cause && !inputCauses.contains cause then return none
  if let some tu := targetUnit? target then
    if (segs.drop 1).any (· == tu) then return some s!"key '{k}' names the target unit {tu} (the node already says it)"
  return keyLint k

/-! ## 6. Running a tier-file core on a loaded tree (the harness itself is in `V1/Controls/Registry.lean`) -/

/-- Run one check's core on a loaded tree; `unit? = some u` limits a unit core to that unit. A requested unit the tree
    does not hold, or a unit core on a tree with no units, is an error, never an empty pass (hole 13). -/
def runCoreOn (fc : FileCore) (inp : CoreIn) (unit? : Option String := none) : IO (Except String CoreOut) := do
  match fc with
  | .global run => return .ok (← run inp)
  | .unit run =>
    if inp.units.isEmpty then return .error "the tree has no units"
    if let some uid := unit? then
      if !(inp.units.any (·.short == uid)) then
        return .error s!"unit {uid} is not in the tree (units: {String.intercalate " " (inp.units.map (·.short)).toList})"
    let mut out : CoreOut := {}
    for u in inp.units do
      if unit?.all (· == u.short) then
        out := out ++ (← run inp u)
    return .ok out

/-! ## 7. Small shared text helpers (moved out of `Checks.lean` in E1) -/

def findSubFrom (haystack needle : Array Char) (startIdx : Nat) : Option Nat := Id.run do
  if needle.isEmpty then return some startIdx
  if startIdx + needle.size > haystack.size then return none
  let limit := haystack.size - needle.size
  let mut i := startIdx
  while i <= limit do
    let mut ok := true
    for k in [:needle.size] do
      if haystack[i + k]! != needle[k]! then
        ok := false
        break
    if ok then return some i
    i := i + 1
  return none

def containsSub (haystack needle : String) : Bool :=
  (findSubFrom haystack.toList.toArray needle.toList.toArray 0).isSome

def clipStr (s : String) (n : Nat := 60) : String :=
  if s.length <= n then s else String.ofList (s.toList.take n) ++ "..."

def stripPrefixIf (s pre : String) : String :=
  if s.startsWith pre then String.ofList (s.toList.drop pre.length) else s

def isAuditMod (mod : String) : Bool :=
  mod == "Audit" || mod.startsWith "Audit."

def unitExpectedMod (u : BookIUnit) : String :=
  s!"Elements.BookI.Prop{pad2 u.num}"

def hasNameGatherErrFor (nameGatherErrs : Array String) (rels : Array String) : Array String :=
  nameGatherErrs.filter fun err => rels.any fun r => containsSub err r

def foundationBuildTimeoutFindings (units : Array BookIUnit)
    (failedBuildMods : Std.HashMap String String) (timedOutMods : Std.HashSet String) : Array Finding := Id.run do
  let mut fs : Array Finding := #[]
  for (m, err) in failedBuildMods.toList do
    if isCoreFoundationModule (units.map (·.num)) m && !timedOutMods.contains m then
      fs := fs.push { key := s!"build:{m}", msg := s!"module {m} build failed: {err}" }
  return fs.push { key := "timeout:build", msg := "timeout: foundation build exceeded time limit" }

def loadRecordToml (inp : CoreIn) (recRel : String) : IO (Except (Array Finding) Base.Value) := do
  let recTxt ← match ← readUtf8File (inp.tree / recRel) with
    | .ok s => pure s
    | .error err => return .error #[{ key := "read_rec", msg := err }]
  match parseTomlStr recTxt with
  | .ok d => return .ok d
  | .error err => return .error #[{ key := "toml", msg := s!"{recRel}: {err}" }]

structure DashRun where
  startLine : Nat
  dashFileLines : Array Nat
  rawDashLines : Array String
  textNorm : String
  leanStartLine : Nat
  leanEndLine : Nat
  fileLineNums : Array Nat
  leanLines : Array String
  codeLines : Array String
  deriving Inhabited

def lineStartsWithDashComment (raw : String) : Bool :=
  (trimStr raw).startsWith "--"

def lineCodeHasNonBullet (codeLine : String) : Bool :=
  !(trimStr (codeLine.replace "·" " ")).isEmpty

def stripDashPrefix (raw : String) : String :=
  let t := trimStr raw
  if t.startsWith "--" then trimStr (String.ofList (t.toList.drop 2)) else t

def dashCommentLineSet (src : String) (sc : Fidelity.ScanResult) : Std.HashSet Nat := Id.run do
  let chars := Fidelity.chars src
  let mut set : Std.HashSet Nat := {}
  for (i, j) in sc.comments do
    let cText := Fidelity.slice chars i j
    if cText.startsWith "--" then
      let ln1 := Fidelity.lineAt chars i
      if ln1 > 0 then set := set.insert (ln1 - 1)
  return set

def segmentProofRuns (body : String) (baseFileLine : Nat) :
    Except String (Array DashRun × Array String × Array String) := do
  let sc ← Fidelity.scan body
  let dashSet := dashCommentLineSet body sc
  let rawLines := ((body.replace "\r\n" "\n").splitOn "\n").toArray
  let codeStr := String.ofList sc.code.toList
  let codeLines := ((codeStr.replace "\r\n" "\n").splitOn "\n").toArray
  let mut runs : Array DashRun := #[]
  let mut curStart : Nat := 0
  let mut curDashLines : Array Nat := #[]
  let mut curDash : Array String := #[]
  let mut curLeanStart : Nat := 0
  let mut curLeanEnd : Nat := 0
  let mut curFileLines : Array Nat := #[]
  let mut curLean : Array String := #[]
  let mut curCode : Array String := #[]
  let mut active := false
  let mut sawBlockSinceDash := false

  for idx in [:rawLines.size] do
    let rLn := rawLines[idx]!
    let cLn := if idx < codeLines.size then codeLines[idx]! else ""
    let hasCode := lineCodeHasNonBullet cLn
    let isDash := !hasCode && dashSet.contains idx && lineStartsWithDashComment rLn
    let isBlock := !hasCode && !isDash && !(trimStr rLn).isEmpty && (trimStr rLn != "·")
    if isDash then
      if active && (!curLean.isEmpty || sawBlockSinceDash) then
        runs := runs.push (DashRun.mk curStart curDashLines curDash (Fidelity.norm (" ".intercalate curDash.toList))
          curLeanStart curLeanEnd curFileLines curLean curCode)
        active := false
        curDashLines := #[]
        curDash := #[]
        curFileLines := #[]
        curLean := #[]
        curCode := #[]
      if !active then
        active := true
        curStart := idx
        curLeanStart := idx + 1
        curLeanEnd := idx
      curDashLines := curDashLines.push (baseFileLine + idx)
      curDash := curDash.push (stripDashPrefix rLn)
      sawBlockSinceDash := false
    else if hasCode then
      if active then
        if curLean.isEmpty then curLeanStart := idx
        curLeanEnd := idx
        curFileLines := curFileLines.push (baseFileLine + idx)
        curLean := curLean.push rLn
        curCode := curCode.push cLn
    else if isBlock then
      if active && curLean.isEmpty then
        sawBlockSinceDash := true
  if active then
    runs := runs.push (DashRun.mk curStart curDashLines curDash (Fidelity.norm (" ".intercalate curDash.toList))
      curLeanStart curLeanEnd curFileLines curLean curCode)
  return (runs, rawLines, codeLines)

def findRunForAt (runs : Array DashRun) (atStr : String) : Except String DashRun :=
  let atNorm := Fidelity.norm atStr
  if atNorm.isEmpty then .error s!"empty 'at' passage selector"
  else
    let matches_ := runs.filter fun r => containsSub r.textNorm atNorm
    if matches_.size == 1 then .ok matches_[0]!
    else if matches_.isEmpty then .error s!"passage 'at' not matched: '{clipStr atStr 40}'"
    else .error s!"ambiguous passage 'at' matched {matches_.size} runs: '{clipStr atStr 40}'"

structure LoadedPropProof where
  nn : String
  recRel : String
  leanRel : String
  leanTxt : String
  pm : PropDeclMeta
  runs : Array DashRun
  rawLines : Array String
  codeLines : Array String
  extraNs : Array String
  elabInfo : PropElabInfo
  deriving Inhabited

structure PropProofFacts where
  timedOutMods : Std.HashSet String
  failedBuildMods : Std.HashMap String String
  builtModules : Array String
  envAuditTimedOut : Bool
  envAuditErr? : Option String
  propMetaMap : Std.HashMap Nat PropDeclMeta
  propElabMap : Std.HashMap Nat PropElabInfo

def loadPropProofRuns (inp : CoreIn) (pf : PropProofFacts) (u : BookIUnit) : IO (Except (Array Finding) LoadedPropProof) := do
  let nn := pad2 u.num
  let recRel := s!"review/I/{nn}.toml"
  let leanRel := s!"Elements/BookI/Prop{nn}.lean"
  let expectedMod := unitExpectedMod u
  if pf.timedOutMods.contains expectedMod then
    return .error #[{ key := s!"timeout:build:{expectedMod}", msg := s!"timeout: {expectedMod} build exceeded time limit" }]
  if let some modErr := pf.failedBuildMods[expectedMod]? then
    return .error #[{ key := s!"build:{expectedMod}", msg := s!"{expectedMod} build failed: {clipStr (trimStr modErr) 80}" }]
  if !pf.builtModules.contains expectedMod then
    return .error #[{ key := s!"build:{expectedMod}", msg := s!"{expectedMod} did not build" }]
  if pf.envAuditTimedOut then
    return .error #[{ key := "timeout:env_audit", msg := "timeout: chain env probe exceeded time limit" }]
  if let some ae := pf.envAuditErr? then
    return .error #[{ key := "env_audit", msg := ae }]
  let leanTxt ← match ← readBookIRaw inp.tree leanRel with
    | .ok s => pure s
    | .error err => return .error #[{ key := "read_lean", msg := err }]
  let some pm := pf.propMetaMap[u.num]?
    | return .error #[{ key := "meta", msg := s!"{leanRel}: missing probe metadata" }]
  if !pm.exists_ then
    return .error #[{ key := "missing_prop", msg := s!"{leanRel}: Prop{u.num} missing" }]
  let some elabInfo := pf.propElabMap[u.num]?
    | return .error #[{ key := "elab", msg := s!"{leanRel}: missing elaboration InfoTree data" }]
  if !elabInfo.ok then
    return .error #[{ key := "elab", msg := s!"{leanRel}: file elaboration reported errors" }]
  let body := proofBodyAfterDecl leanTxt pm
  let baseFileLine := if pm.selEndLine == 0 then 1 else pm.selEndLine
  let (runs, rawLines, codeLines) ← match segmentProofRuns body baseFileLine with
    | .ok r => pure r
    | .error err => return .error #[{ key := "scan", msg := err }]
  let scFull := (Fidelity.scan leanTxt).toOption.getD {}
  let (_, fileOpens) := collectCodeTokensAndOpens (String.ofList scFull.code.toList)
  let extraNs := #[s!"Elements.BookI.Prop{u.num}", "Elements.BookI", "Elements", "Elements.Tacit"] ++ fileOpens
  return .ok { nn, recRel, leanRel, leanTxt, pm, runs, rawLines, codeLines, extraNs, elabInfo }

def linesConstNames (elabInfo : PropElabInfo) (lineNums : Array Nat) : Array String := Id.run do
  let mut lineSet : Std.HashSet Nat := {}
  for ln in lineNums do lineSet := lineSet.insert ln
  let mut out : Array String := #[]
  for cr in elabInfo.constRefs do
    if lineSet.contains cr.line then
      if !out.contains cr.name then out := out.push cr.name
  return out

/-- RFC 3339 observation envelope, shared by all offline API readers (X10 §7). -/
structure Observation where
  schema : String
  observed_at : String
  repo : String
  request : String
  status : Nat
  body : Lean.Json
  deriving Inhabited

/-- Read only canonical relative paths, rejecting a symlink at every component below the root. The root itself may
    be reached through an alias (`/tmp`, a linked home): the frozen resolver accepts it and digests its real path
    (`Inputs.lean`, `resolveDirInput`), so the reader starts from the same real path (review W05 fix 02). -/
private def readOutside (root? : Option System.FilePath) (kind rel : String) : IO (Except Finding String) := do
  let anchor := kind ++ "/" ++ rel
  let some root := root? | return .error (inputMissing ("--" ++ kind) "outside input not supplied")
  if rel.isEmpty || (System.FilePath.mk rel).isAbsolute || rel.contains '\\' || rel.contains '\x00' ||
      rel.contains ':' || rel.toList.any Char.isWhitespace ||
      (rel.splitOn "/").any (fun s => s.isEmpty || s == "." || s == "..") then
    return .error (inputUnreadable ("--" ++ kind) "noncanonical outside path")
  try
    let mut p ← IO.FS.realPath root
    if (← p.symlinkMetadata).type != .dir then return .error (inputUnreadable anchor "outside root is not a directory")
    let parts := (rel.splitOn "/").toArray
    for i in [:parts.size] do
      p := p / parts[i]!
      let m ← try p.symlinkMetadata catch e =>
        if (match e with | .noFileOrDirectory .. => true | _ => false) then return .error (inputMissing anchor "outside file absent")
        else return .error (inputUnreadable anchor "outside path unreadable")
      if m.type == .symlink || (i + 1 < parts.size && m.type != .dir) ||
          (i + 1 == parts.size && m.type != .file) then
        return .error (inputUnreadable anchor "symlink or non-regular outside input")
    match ← readUtf8File p with
    | .error _ => return .error (inputUnreadable anchor "outside input unreadable or invalid UTF-8")
    | .ok s =>
      if s.isEmpty then return .error (inputEmpty anchor "zero-byte outside input")
      return .ok s
  catch e =>
    if (match e with | .noFileOrDirectory .. => true | _ => false) then return .error (inputMissing anchor "outside root absent")
    return .error (inputUnreadable anchor "outside input unreadable")

def readEvidence (inp : CoreIn) (rel : String) : IO (Except Finding String) :=
  readOutside inp.evidence? "evidence" rel

def readPolicy (inp : CoreIn) (rel : String) : IO (Except Finding String) :=
  readOutside inp.policy? "policy" rel

def listEvidence (inp : CoreIn) (sub : String) : IO (Except Finding (Array String)) := do
  let anchor := "evidence/" ++ sub
  let some root := inp.evidence? | return .error (inputMissing "--evidence" "outside input not supplied")
  if (System.FilePath.mk sub).isAbsolute || sub.contains '\\' || sub.contains '\x00' ||
      sub.contains ':' || sub.toList.any Char.isWhitespace ||
      (!sub.isEmpty && (sub.splitOn "/").any (fun s => s.isEmpty || s == "." || s == "..")) then
    return .error (inputUnreadable "--evidence" "noncanonical evidence directory")
  try
    -- As `readOutside`: the root's real path, then no symlink below it (review W05 fix 02).
    let mut p ← IO.FS.realPath root
    if (← p.symlinkMetadata).type != .dir then return .error (inputUnreadable anchor "evidence root is not a directory")
    if !sub.isEmpty then
      for s in sub.splitOn "/" do
        p := p / s
        let m ← p.symlinkMetadata
        if m.type != .dir then return .error (inputUnreadable anchor "symlink or non-directory on evidence path")
    let entries ← walkTreeEntries p [] [] true
    if entries.any (fun (_, k) => k != .file) then
      return .error (inputUnreadable anchor "symlink or special evidence entry")
    let pathPrefix := if sub.isEmpty then "evidence/" else anchor ++ "/"
    return .ok (sortStrs (entries.map fun (rel, _) => pathPrefix ++ rel))
  catch e =>
    if (match e with | .noFileOrDirectory .. => true | _ => false) then return .error (inputMissing anchor "evidence directory absent")
    return .error (inputUnreadable anchor "evidence directory unreadable")

private def strictLines (txt : String) : Array String :=
  let xs := (txt.splitOn "\n").toArray
  if txt.endsWith "\n" then xs.pop else xs

def parseTsvStrict (anchor : String) (txt : String) (header : Array String) : Except Finding (Array (Array String)) := do
  if txt.isEmpty then throw (inputEmpty anchor "TSV has no data rows")
  let bad := inputMalformed anchor "TSV header, row width or trailing field invalid"
  let lines := strictLines txt
  if header.isEmpty || lines.isEmpty || lines[0]! != String.intercalate "\t" header.toList then throw bad
  let mut out := #[]
  for line in lines.extract 1 lines.size do
    let row := (line.splitOn "\t").toArray
    if row.size != header.size || (row.back! == "" && header.back! != "") then throw bad
    out := out.push row
  if out.isEmpty then throw (inputEmpty anchor "TSV has no data rows")
  return out

/-- JSON parsers collapse duplicate keys. Reject those keys, including escaped spellings and nested objects,
    before a consumer can mistake a truncated/ambiguous capture for a complete observation. -/
private def jsonUniqueKeys (txt : String) : Bool := Id.run do
  let cs := txt.toList.toArray
  let mut stack : Array (Array String) := #[]
  let mut i := 0
  while i < cs.size do
    if cs[i]! == '{' then stack := stack.push #[]
    else if cs[i]! == '}' then stack := stack.pop
    else if cs[i]! == '"' then
      let start := i
      i := i + 1
      let mut escaped := false
      while i < cs.size do
        if !escaped && cs[i]! == '"' then break
        if !escaped && cs[i]! == '\\' then escaped := true else escaped := false
        i := i + 1
      let stop := i + 1
      let mut next := stop
      while next < cs.size && cs[next]!.isWhitespace do next := next + 1
      if next < cs.size && cs[next]! == ':' then
        if stack.isEmpty then return false
        let token := String.ofList (cs.extract start stop).toList
        let .ok value := Lean.Json.parse token | return false
        let .ok key := value.getStr? | return false
        let keys := stack.back!
        if keys.contains key then return false
        stack := stack.set! (stack.size - 1) (keys.push key)
    i := i + 1
  return true

def parseJsonLines (anchor : String) (txt : String) : Except Finding (Array Lean.Json) := do
  if txt.isEmpty then throw (inputEmpty anchor "JSONL has no objects")
  let mut out := #[]
  for line in strictLines txt do
    if !jsonUniqueKeys line then throw (inputMalformed anchor "duplicate JSONL object key")
    let j ← match Lean.Json.parse line with
      | .ok j => pure j
      | .error _ => throw (inputMalformed anchor "invalid JSONL object")
    match j with
    | .obj _ => out := out.push j
    | _ => throw (inputMalformed anchor "JSONL line is not an object")
  return out

def parseTomlStrict (anchor : String) (txt : String) : Except Finding Base.Value :=
  match parseTomlStr txt with
  | .ok v => .ok v
  | .error _ => .error (inputMalformed anchor "invalid TOML")

def sha256Hex (bytes : ByteArray) : String := Base.Sha256.digest bytes

def readObservation (anchor : String) (txt : String) : Except Finding Observation := do
  let bad := inputMalformed anchor "expected stoicheia.observation/1 envelope"
  if !jsonUniqueKeys txt then throw bad
  let j ← (Lean.Json.parse txt).mapError (fun _ => bad)
  let fields ← j.getObj?.mapError (fun _ => bad)
  if fields.size != 6 then throw bad
  for (k, _) in fields.toArray do
    if !(#["schema", "observed_at", "repo", "request", "status", "body"].contains k) then throw bad
  let get := fun k => (j.getObjValAs? String k).mapError (fun _ => bad)
  let schema ← get "schema"
  let observed_at ← get "observed_at"
  let repo ← get "repo"
  let request ← get "request"
  let status ← (j.getObjValAs? Nat "status").mapError (fun _ => bad)
  let body ← (j.getObjVal? "body").mapError (fun _ => bad)
  if schema != "stoicheia.observation/1" || (parseRfc3339 observed_at).isNone ||
      !(#["public", "private"].contains repo) || (trimStr request).isEmpty || status < 100 || status > 599 then throw bad
  return { schema, observed_at, repo, request, status, body }

/-! I0 step 20 (M3, after W05's part 7): Heath's shared normaliser, `Heath.tokens`, for E15 and E21. -/
namespace Heath

/-- Only typographical equivalences allowed by R603. ASCII case is significant. -/
private def typography (s : String) : String := Id.run do
  let mut out := s.replace "\r\n" "\n"
  for (a, b) in [
      ("ﬀ", "ff"), ("ﬁ", "fi"), ("ﬂ", "fl"), ("ﬃ", "ffi"), ("ﬄ", "ffl"),
      ("ﬅ", "st"), ("ﬆ", "st"), ("æ", "ae"), ("Æ", "AE"), ("œ", "oe"), ("Œ", "OE"),
      ("‘", "'"), ("’", "'"), ("‚", "'"), ("‛", "'"),
      ("“", "\""), ("”", "\""), ("„", "\""), ("‟", "\""),
      ("‐", "-"), ("‑", "-"), ("‒", "-"), ("–", "-"), ("—", "-"), ("−", "-"),
      ("ᴀ", "A"), ("ʙ", "B"), ("ᴄ", "C"), ("ᴅ", "D"), ("ᴇ", "E"),
      ("ꜰ", "F"), ("ɢ", "G"), ("ʜ", "H"), ("ɪ", "I"), ("ᴊ", "J"),
      ("ᴋ", "K"), ("ʟ", "L"), ("ᴍ", "M"), ("ɴ", "N"), ("ᴏ", "O"),
      ("ᴘ", "P"), ("ꞯ", "Q"), ("ʀ", "R"), ("ꜱ", "S"), ("ᴛ", "T"),
      ("ᴜ", "U"), ("ᴠ", "V"), ("ᴡ", "W"), ("ʏ", "Y"), ("ᴢ", "Z")] do
    out := out.replace a b
  return out

def isSpace (c : Char) : Bool := c.isWhitespace || c == '\u00a0' || c == '\u202f'

/-- Latin letters, including the extended and phonetic Latin blocks. Keeping
    them in words prevents both accidental word splitting and script wildcards. -/
def isLatinLetter (c : Char) : Bool :=
  let n := c.toNat
  c.isAlpha || (0xc0 <= n && n <= 0x2af && c != '×' && c != '÷') ||
  (0x1d00 <= n && n <= 0x1eff) || (0x2c60 <= n && n <= 0x2c7f) ||
  (0xa720 <= n && n <= 0xa7ff) || (0xab30 <= n && n <= 0xab6f) ||
  (0xff21 <= n && n <= 0xff3a) || (0xff41 <= n && n <= 0xff5a)

/-- Collapse spaces (including spaces next to punctuation), rejoin alphabetic line-end
hyphenation, expand the listed ligatures/quote/dash/small-cap glyphs. Retain every other
character. Token boundaries distinguish e.g. AB from CAB and AB from A B. -/
def tokens (text : String) (lineEnds : Bool := false) : Array String := Id.run do
  let cs := (typography text).toList.toArray
  let mut chars : Array Char := #[]
  let mut i := 0
  while i < cs.size do
    if cs[i]! == '-' && !chars.isEmpty && isLatinLetter chars.back! then
      let mut j := i + 1
      while j < cs.size && (cs[j]! == ' ' || cs[j]! == '\t') do j := j + 1
      if j < cs.size && cs[j]! == '\n' then
        j := j + 1
        while j < cs.size && isSpace cs[j]! do j := j + 1
        if j < cs.size && isLatinLetter cs[j]! then
          -- Retain a lexical compound's hyphen across a line break. Other
          -- alphabetic line-end hyphens (dis-covered, pro-positions) rejoin.
          let wordStart := String.ofList ((chars.toList.reverse.takeWhile isLatinLetter).reverse)
          if #["non", "so", "self", "well", "ill", "fore", "straight", "right", "left",
              "two", "three", "four", "half"].contains wordStart.toLower then
            chars := chars.push '-'
          i := j
          continue
    chars := chars.push cs[i]!
    i := i + 1
  let mut out : Array String := #[]
  let mut word := ""
  for c in chars do
    if isLatinLetter c || c.isDigit then word := word.push c
    else
      if !word.isEmpty then out := out.push word; word := ""
      if !isSpace c then out := out.push (String.singleton c)
      else if lineEnds && c == '\n' then out := out.push "\n"
  if !word.isEmpty then out := out.push word
  return out

end Heath

end V1.Controls
