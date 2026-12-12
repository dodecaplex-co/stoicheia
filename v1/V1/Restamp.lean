import V1.Common
import V1.Prove
import V1.Agree
import V1.Reads
import V1.Tag
import V1.Chain.Types
import V1.Chain.Context
import V1.Chain.Checks
-- I1 re-cut (gofaster5 F1): E10's functions live in V1/Controls/E10.lean since E1 (Checks imports it)
import V1.Controls.E10

/-!
# `v1 restamp`: re-stamp the Book I review records (control E10)

`v1 restamp TREE --signoff FILE [--work DIR] [--no-git] [--test]`

Writes, in every `review/I/NN.toml` of `TREE`, the stamps that control E10
(`V1.Chain.checkRecordStamps`, edge `record_stamps`) compares: `[statement].fingerprint` and
`[review].commit`, `lean`, `text`, `page`, `lemmas`, `verdict`. Each value is computed from the
tree's current bytes by the very functions E10 runs (`computeExpectedFingerprint`,
`computeExpectedTextHash`, `computeExpectedPageHash`, `computeExpectedLemmasHash`,
`computeExpectedVerdictHash`, `sha16Prefix`), so the stamp written is the stamp E10 expects.

It also writes one line, `[review].restamp`, naming the owner's sign-off (date, words,
and the tree it was given for). That key is not a stamp: `verdict` binds it, with every other
non-stamp key of `[review]`, so a later edit to it turns E10 red.

It never writes a reading: `stage`, `reviewer`, `run`, `items`, `read`, `read_lean`, `gate`,
`settled` and `unread` are left exactly as they are, and every other section of the record too
(the read-back below proves it for each record before anything is written).

It refuses, and writes nothing, unless all of these hold, in this order:
1. a sign-off file is given, outside `TREE`, of the form below, and its `tree_sha256` is the
   tree's (`V1.treeSha256`, as `v1 tag` computes it);
2. a sign-off marked `test = true` comes with `--test`, and only then;
3. the commit: when `TREE/.git` exists, the signed `commit` is `HEAD` and `git status` is clean;
   without `.git`, `--no-git` must be given and the commit is written unchecked;
4. `v1 prove TREE` passes (build, ReleaseI, Facts, environment audit, leanchecker);
5. `v1 agree TREE` passes;
6. the chain context builds (`lake build` ok, fresh `Certificate/Facts.lean` facts), with 48 units,
   and E09 (`facts_match` on each unit and `facts_global`) passes;
7. every record can be rewritten line by line and reads back as planned;
8. the tree's bytes are still the signed ones after the gates ran.
After writing, it runs E10 itself on every record; if any record is not fresh it puts every
file back as it was and fails.

The sign-off file (TOML, kept outside the tree, beside the ruling that gave it):

    act = "restamp"
    commit = "<7-40 lower-case hex: the commit the tree is a checkout of>"
    tree_sha256 = "<64 hex: printed by `v1 restamp TREE` as RESTAMP tree_sha256>"
    ruling = "R<digits>"
    date = "YYYY-MM-DD"
    owner = "<who gave the word; checked, never written into the records>"
    words = "<the owner's words, one plain line>"
    test = true            # only for a placeholder sign-off; then owner and words say TEST
-/

namespace V1.Restamp

open V1.Chain

/-- The `[review]` keys E10 compares besides `[statement].fingerprint` (`computeExpectedVerdictHash`'s list). -/
def reviewStampKeys : Array String := #["commit", "lean", "text", "page", "lemmas", "verdict"]

/-- The `[review]` key holding the owner's sign-off line. Not a stamp, so `verdict` binds it. -/
def signoffKey : String := "restamp"

/-- The reading fields of `[review]`: never written here. -/
def readingKeys : Array String :=
  #["stage", "reviewer", "run", "items", "read", "read_lean", "gate", "settled", "unread"]

structure SignOff where
  commit : String
  treeSha : String
  ruling : String
  date : String
  owner : String
  words : String
  test : Bool
  deriving Repr, Inhabited, BEq

private def hasUpperTest (s : String) : Bool := (s.splitOn "TEST").length > 1

/-- One plain line: no control characters, quotes, backslashes or backticks. -/
def isPlainLine (s : String) : Bool :=
  s.toList.all fun c => c.toNat >= 0x20 && c.toNat != 0x7f && c != '"' && c != '\\' && c != '`'

/-- The line written as `[review].restamp`. It names no person: the records ship in the public cut. -/
def SignOff.line (s : SignOff) : String :=
  let pre := if s.test then "TEST, not the owner's word: " else ""
  s!"{pre}{s.date}, the owner's sign-off: {s.words} (tree sha256:{String.ofList (s.treeSha.toList.take 16)})"

/-- Public records must not acquire a ruling word (R + two to four digits, optionally an item). -/
def hasRulingWord (s : String) : Bool := Id.run do
  let cs := s.toList.toArray
  let word := fun c => c.isAlphanum || c == '_'
  for i in [:cs.size] do
    if cs[i]! != 'R' || (i > 0 && word cs[i - 1]!) then continue
    let tail := cs.toList.drop (i + 1)
    let digits := tail.takeWhile Char.isDigit
    if digits.length >= 2 && digits.length <= 4 &&
        !((tail.drop digits.length).head?.any word) then return true
  return false

/-- Guard both the writer and the parsed read-back; the private ruling and name stay outside. -/
def checkSignoffLine (owner line : String) : Except String Unit := do
  if !isPlainLine line then throw "restamp line is not a plain line"
  if hasRulingWord line then throw "restamp line contains a ruling id"
  if !owner.isEmpty && (line.splitOn owner).length > 1 then
    throw "restamp line contains the sign-off's owner"

def checkRecordSignoff (text owner : String) : Except String Unit := do
  let doc ← parseTomlStr text
  let some line := valField? doc "review" >>= fun r => valFieldStr? r signoffKey
    | throw "record has no restamp line"
  checkSignoffLine owner line

def signOffKeys : Array String :=
  #["act", "commit", "tree_sha256", "ruling", "date", "owner", "words", "test"]

def parseSignOff (text : String) : Except String SignOff := do
  let doc ← parseTomlStr text
  let some pairs := valDict? doc | throw "sign-off is not a TOML table"
  for (k, _) in pairs do
    if !signOffKeys.contains k then throw s!"unknown sign-off key '{k}'"
  let reqStr := fun (k : String) =>
    match valFieldStr? doc k with
    | some s =>
      let t := trimStr s
      if t.isEmpty then Except.error s!"empty {k}" else Except.ok t
    | none => Except.error s!"missing string field '{k}'"
  let act ← reqStr "act"
  if act != "restamp" then throw s!"act is '{act}', not 'restamp'"
  let commit ← reqStr "commit"
  if !isHexCommitHash commit then throw s!"invalid commit '{commit}' (7 to 40 lower-case hex digits)"
  let sha ← reqStr "tree_sha256"
  if !isHexLower64 sha then throw s!"invalid tree_sha256 '{sha}'"
  let ruling ← reqStr "ruling"
  if !isRulingId ruling then throw s!"invalid ruling '{ruling}' (expected R<digits>)"
  let date ← reqStr "date"
  if !isIsoDate date then throw s!"invalid date '{date}' (expected YYYY-MM-DD)"
  let owner ← reqStr "owner"
  let words ← reqStr "words"
  if hasPending owner || hasPending words then throw "owner/words still pending"
  if !isPlainLine owner || !isPlainLine words then
    throw "owner and words must be plain single lines (no quote, backslash, backtick or control character)"
  if words.length > 300 then throw "words longer than 300 characters"
  let test ← match valField? doc "test" with
    | none => pure false
    | some (.bool b) => pure b
    | some _ => throw "test must be true or false"
  if test && !(hasUpperTest owner && hasUpperTest words) then
    throw "a test sign-off says TEST in both owner and words"
  if !test && hasUpperTest owner then
    throw "owner says TEST but the sign-off is not marked test = true"
  let so : SignOff := { commit, treeSha := sha, ruling, date, owner, words, test }
  checkSignoffLine owner so.line
  return so

/-! ## Line-level rewrite of one `key = "value"` (ported from the old `review_stamp.set_stamp`) -/

private def isHWs (c : Char) : Bool := c == ' ' || c == '\t'
-- record-reads: `lstrip`, `strip` and `startsKey` are public for `V1/Record.lean`'s line rewrites (same bodies).
def lstrip (s : String) : String := String.ofList (s.toList.dropWhile isHWs)
def strip (s : String) : String :=
  String.ofList ((s.toList.dropWhile isHWs).reverse.dropWhile isHWs).reverse

/-- `^\s*\[\s*name\s*\]\s*(#.*)?$` -/
def isTableHeader (line name : String) : Bool :=
  match (lstrip line).toList with
  | '[' :: rest =>
    let inner := rest.takeWhile (· != ']')
    match rest.drop inner.length with
    | ']' :: tail =>
      let tl := lstrip (String.ofList tail)
      strip (String.ofList inner) == name && (tl.isEmpty || tl.startsWith "#")
    | _ => false
  | _ => false

def startsKey (line key : String) : Bool :=
  let l := lstrip line
  l.startsWith key && (lstrip (String.ofList (l.toList.drop key.length))).startsWith "="

/-- `^\s*key\s*=\s*"[^"\\]*"\s*(#.*)?$` -/
def isPlainKeyLine (line key : String) : Bool :=
  let l := lstrip line
  if !l.startsWith key then false else
  match (lstrip (String.ofList (l.toList.drop key.length))).toList with
  | '=' :: r2 =>
    match (lstrip (String.ofList r2)).toList with
    | '"' :: r3 =>
      let body := r3.takeWhile (fun c => c != '"' && c != '\\')
      match r3.drop body.length with
      | '"' :: tail =>
        let t := lstrip (String.ofList tail)
        t.isEmpty || t.startsWith "#"
      | _ => false
    | _ => false
  | _ => false

/-- `text` with `key = "value"` in its `[sec]`: that key's line rewritten if it is there, or a
    new line after the section's last line of content. Nothing else changes. -/
def setKeyLine (text sec key value : String) : Except String String := do
  if !isPlainLine value then throw s!"value for {key} is not a plain line"
  let lines := (text.splitOn "\n").toArray
  let some start := (List.range lines.size).find? (fun i => isTableHeader lines[i]! sec)
    | throw s!"there is no [{sec}] section"
  let mut stop := lines.size
  for i in [start + 1:lines.size] do
    if (lstrip lines[i]!).startsWith "[" then
      stop := i
      break
  let newLine := s!"{key} = \"{value}\""
  for i in [start + 1:stop] do
    if startsKey lines[i]! key then
      if !isPlainKeyLine lines[i]! key then
        throw s!"[{sec}] `{key}` is not on a line of its own, as {key} = \"...\""
      return String.intercalate "\n" (lines.set! i newLine).toList
  let mut last := start
  for i in [start + 1:stop] do
    let s := strip lines[i]!
    if !s.isEmpty && !s.startsWith "#" then last := i
  let out := (lines.extract 0 (last + 1)).push newLine ++ lines.extract (last + 1) lines.size
  return String.intercalate "\n" out.toList

/-- The public sign-off writer always applies the ruling/name guard. -/
def setSignoffLine (text owner line : String) : Except String String := do
  checkSignoffLine owner line
  setKeyLine text "review" signoffKey line

/-! ## One record -/

structure Plan where
  unit : BookIUnit
  rel : String
  oldText : String
  newText : String
  /-- Keys whose value changes, in write order. -/
  changes : Array String
  deriving Inhabited

-- record-reads: `dropKeys` and `sameJson` are public for `V1/Record.lean`'s read-back (same bodies).
def dropKeys (v : Base.Value) (ks : Array String) : Base.Value :=
  match v with
  | .dict ps => .dict (ps.filter fun p => !ks.contains (Base.text p.1))
  | other => other

def sameJson (a b : Base.Value) : Bool :=
  match cjDigest a, cjDigest b with
  | .ok x, .ok y => x == y
  | _, _ => false

/-- Compute every stamp of `u`'s record from the tree's current bytes, rewrite the stamp lines,
    and read the result back. Writes nothing. -/
def planRecord (ctx : ChainCtx) (u : BookIUnit) (commit signLine owner : String) :
    IO (Except String Plan) := do
  let nn := pad2 u.num
  let rel := s!"review/I/{nn}.toml"
  let leanRel := s!"Elements/BookI/Prop{nn}.lean"
  let path := ctx.tree / rel
  if !(← isRegularFile path) then return .error s!"{rel}: missing"
  let old ← match ← readUtf8File path with
    | .ok s => pure s
    | .error e => return .error s!"{rel}: {e}"
  if old.contains '\r' then return .error s!"{rel}: carriage return in the record (LF line ends only)"
  let oldDoc ← match parseTomlStr old with
    | .ok d => pure d
    | .error e => return .error s!"{rel}: {e}"
  if (valField? oldDoc "statement").isNone then return .error s!"{rel}: missing [statement]"
  let some oldRev := valField? oldDoc "review" | return .error s!"{rel}: missing [review]"
  -- The stamps, from the current bytes, by E10's own functions.
  let fp ← match V1.Controls.E10.computeExpectedFingerprint ctx.freshByRef u with
    | .ok s => pure s
    | .error e => return .error s!"{rel}: fingerprint: {e}"
  if !(← isRegularFile (ctx.tree / leanRel)) then return .error s!"{rel}: missing {leanRel}"
  let leanH := V1.Controls.E10.sha16Prefix (← IO.FS.readBinFile (ctx.tree / leanRel))
  let textH ← match computeExpectedTextHash oldDoc with
    | .ok s => pure s
    | .error e => return .error s!"{rel}: text: {e}"
  let pageH ← V1.Controls.E10.computeExpectedPageHash ctx.tree u
  let lemmasH ← match ← V1.Controls.E10.computeExpectedLemmasHash (V1.Controls.CoreIn.ofCtx ctx) (V1.Controls.E10.facts ctx u) u with
    | .ok s => pure s
    | .error f => return .error s!"{rel}: lemmas: {f.msg}"
  let writes : Array (String × String × String) := #[
    ("statement", "fingerprint", fp),
    ("review", "commit", commit),
    ("review", "lean", leanH),
    ("review", "text", textH),
    ("review", "page", pageH),
    ("review", "lemmas", lemmasH),
    ("review", signoffKey, signLine)
  ]
  let mut t := old
  for (sec, k, v) in writes do
    match (if k == signoffKey then setSignoffLine t owner v else setKeyLine t sec k v) with
    | .ok t' => t := t'
    | .error e => return .error s!"{rel}: {e}"
  -- `verdict` binds every non-stamp key of [review], the sign-off line among them.
  let midDoc ← match parseTomlStr t with
    | .ok d => pure d
    | .error e => return .error s!"{rel}: does not parse after rewrite: {e}"
  let some midRev := valField? midDoc "review" | return .error s!"{rel}: [review] lost in rewrite"
  let verdictH ← match V1.Controls.E10.computeExpectedVerdictHash midRev with
    | .ok s => pure s
    | .error e => return .error s!"{rel}: verdict: {e}"
  t ← match setKeyLine t "review" "verdict" verdictH with
    | .ok t' => pure t'
    | .error e => return .error s!"{rel}: {e}"
  -- Read back: every stamp as planned; the record's words and its reading untouched.
  let newDoc ← match parseTomlStr t with
    | .ok d => pure d
    | .error e => return .error s!"{rel}: does not parse after rewrite: {e}"
  let some newRev := valField? newDoc "review" | return .error s!"{rel}: [review] lost in rewrite"
  match checkRecordSignoff t owner with
  | .error e => return .error s!"{rel}: {e}"
  | .ok () => pure ()
  let allWrites := writes.push ("review", "verdict", verdictH)
  for (sec, k, v) in allWrites do
    let got := (valField? newDoc sec >>= fun s => valFieldStr? s k).getD ""
    if got != v then return .error s!"{rel}: {sec}.{k} reads back as '{got}', not '{v}'"
  match computeExpectedTextHash newDoc with
  | .ok h => if h != textH then return .error s!"{rel}: the record's text changed in rewrite"
  | .error e => return .error s!"{rel}: text after rewrite: {e}"
  let keep := reviewStampKeys.push signoffKey
  if !sameJson (dropKeys oldRev keep) (dropKeys newRev keep) then
    return .error s!"{rel}: a reading field of [review] changed in rewrite"
  match V1.Controls.E10.computeExpectedVerdictHash newRev with
  | .ok h => if h != verdictH then return .error s!"{rel}: verdict does not read back"
  | .error e => return .error s!"{rel}: verdict after rewrite: {e}"
  let mut changes : Array String := #[]
  for (sec, k, v) in allWrites do
    let before := (valField? oldDoc sec >>= fun s => valFieldStr? s k).getD ""
    if before != v then changes := changes.push k
  return .ok { unit := u, rel, oldText := old, newText := t, changes }

/-! ## Commit check (read-only git) -/

-- tagwrite begin
def checkGitCommit (tree : System.FilePath) (commit : String)
    (timeoutMs? : Option Nat := none) : IO (Except String String) := do
  -- A broken directory cannot be a checkout. Refuse it before spawning git (also the no-git test path).
  if !(← isRegularFile (tree / ".git/HEAD")) then return .error "cannot read .git/HEAD"
  let env : Array (String × Option String) :=
    #[("GIT_OPTIONAL_LOCKS", some "0"), ("GIT_TERMINAL_PROMPT", some "0")]
  -- Review G6 fix 03: repository config cannot blind the clean-tree check (status.showUntrackedFiles=no,
  -- core.fsmonitor, a stale untracked cache); the command line wins over every config file.
  let base := #[s!"--git-dir={tree / ".git"}", s!"--work-tree={tree}", "-c", "core.fsmonitor=false",
    "-c", "core.untrackedCache=false"]
  let run := fun (xs : Array String) => runProcTimed "git" (base ++ xs) none env timeoutMs?
  try
    let r1 ← run #["rev-parse", "--verify", "--quiet", commit ++ "^{commit}"]
    if r1.timedOut then return .error "timeout:git_state"
    if r1.exitCode != 0 then return .error s!"commit {commit} is not a commit of {tree / ".git"}"
    let full := trimStr r1.stdout
    let r2 ← run #["rev-parse", "--verify", "HEAD"]
    if r2.timedOut then return .error "timeout:git_state"
    if r2.exitCode != 0 then return .error "cannot read HEAD"
    let head := trimStr r2.stdout
    if head != full then return .error s!"HEAD is {head}, not the signed commit {full}"
    let r3 ← run #["status", "--porcelain", "--untracked-files=all"]
    if r3.timedOut then return .error "timeout:git_state"
    if r3.exitCode != 0 then return .error "git status failed"
    if !(trimStr r3.stdout).isEmpty then
      return .error "the working tree differs from the signed commit (git status is not clean)"
    return .ok full
  catch e => return .error s!"git: {e}"
-- tagwrite end

/-! ## The command -/

structure Opts where
  tree : System.FilePath
  signoff? : Option System.FilePath := none
  work? : Option System.FilePath := none
  noGit : Bool := false
  test : Bool := false

private def restore (tree : System.FilePath) (written : Array Plan) : IO (Array String) := do
  let mut errs : Array String := #[]
  for p in written do
    try IO.FS.writeFile (tree / p.rel) p.oldText
    catch e => errs := errs.push s!"could not restore {p.rel}: {e}"
  return errs

private def recordEdge (u : BookIUnit) : ConcreteEdge :=
  { key := s!"record_stamps@record:{u.short}", id := "record_stamps", fromNodes := #[],
    toNode := s!"record:{u.short}", check := "record_stamps", status := .built,
    unit? := some u, label := s!"record:{u.short}" }

/-- Returns the outcome, the lines to print, and the summary detail. -/
def restampImpl (requireAll48 : Bool) (o : Opts) : IO (Outcome × Array String × String) := do
  let tree := o.tree
  if !(← isPathDir tree) then return (.badInput, #[], s!"not a directory: {tree}")
  let treeSha ← match ← treeSha256 tree with
    | .ok s => pure s
    | .error e => return (.badInput, #[], e)
  let mut log : Array String := #[s!"RESTAMP tree_sha256 {treeSha}"]
  -- 1. The owner's sign-off, bound to these bytes.
  let some sPath := o.signoff?
    | return (.badInput, log, "refused, nothing written: no sign-off (--signoff FILE); the owner signs the tree_sha256 above")
  if ← pathsOverlapOrSame tree sPath then
    return (.badInput, log, s!"refused, nothing written: the sign-off file {sPath} lies inside the tree")
  if !(← isRegularFile sPath) then
    return (.badInput, log, s!"refused, nothing written: missing sign-off file {sPath}")
  let sText ← match ← readUtf8File sPath with
    | .ok s => pure s
    | .error e => return (.badInput, log, s!"refused, nothing written: {e}")
  let so ← match parseSignOff sText with
    | .ok s => pure s
    | .error e => return (.badInput, log, s!"refused, nothing written: {sPath}: {e}")
  -- 2. A test sign-off only in a test run, and a test run only with a test sign-off.
  if so.test && !o.test then
    return (.badInput, log, "refused, nothing written: the sign-off is marked test = true; a test run needs --test")
  if o.test && !so.test then
    return (.badInput, log, "refused, nothing written: --test needs a sign-off marked test = true")
  if so.treeSha != treeSha then
    return (.badInput, log, s!"refused, nothing written: the sign-off is for tree {so.treeSha}, not this tree {treeSha}")
  log := log.push s!"RESTAMP sign-off {so.ruling} {so.date}{if so.test then " (TEST)" else ""}: commit {so.commit}"
  -- 3. The commit the records will name.
  if ← (tree / ".git").pathExists then
    if o.noGit then
      return (.badInput, log, "refused, nothing written: --no-git given, but the tree has .git; the commit is checked against it")
    match ← checkGitCommit tree so.commit with
    | .ok full => log := log.push s!"RESTAMP commit {so.commit} is HEAD ({full}); working tree clean"
    | .error e => return (.fail, log, s!"refused, nothing written: {e}")
  else
    if !o.noGit then
      return (.badInput, log, "refused, nothing written: the tree has no .git, so the commit cannot be checked; run it in a checkout at the signed commit, or pass --no-git for a copy")
    log := log.push s!"RESTAMP commit {so.commit} written unchecked (no .git; --no-git)"
  let work ← match o.work? with
    | some w => pure w
    | none => defaultWorkDir tree
  if ← workOverlapsTree tree work then
    return (.badInput, log, s!"refused, nothing written: work directory overlaps the tree: {work}")
  -- 4-6. The gates, on the tree as it is.
  -- V2 has a separate binder approval map. Only the test-only single-unit API selects its fixture map.
  let binders? := if requireAll48 then none else some (tree / "Certificate/release-i-binders.toml")
  let (po, pd) ← proveTree tree (some work) (bindersOpt? := binders?)
  log := log.push s!"RESTAMP gate prove {po.label}: {pd}"
  if po != .pass then return (.fail, log, "refused, nothing written: v1 prove did not pass")
  let (ao, ad) ← if requireAll48 then agreeTree tree (some work) else agreeTreeSinglePropFixture tree (some work)
  log := log.push s!"RESTAMP gate agree {ao.label}: {ad}"
  if ao != .pass then return (.fail, log, "refused, nothing written: v1 agree did not pass")
  let ctx ← match ← buildChainCtx tree work none requireAll48 with
    | .ok c => pure c
    | .error e => return (.fail, log, s!"refused, nothing written: chain context: {e}")
  if !ctx.buildOk then
    return (.fail, log, "refused, nothing written: lake build failed in the chain context")
  if !ctx.factsOutcome.isPass || ctx.freshByRef.isEmpty then
    return (.fail, log, s!"refused, nothing written: no fresh facts from Certificate/Facts.lean: {repr ctx.factsOutcome}")
  if requireAll48 && ctx.units.size != 48 then
    return (.fail, log, s!"refused, nothing written: {ctx.units.size} units, not 48")
  log := log.push s!"RESTAMP gate build PASS: {ctx.builtModules.size} modules built; fresh facts, {ctx.freshByRef.size} entries"
  -- E09 is E10's upstream: use its registered checker bodies, including the global check.
  let mut factsBad : Array String := #[]
  for u in ctx.units do
    let e := { (recordEdge u) with
      key := s!"facts_match@facts:{u.short}", id := "facts_match",
      check := "facts_match", toNode := s!"facts:{u.short}" }
    let r ← checkFactsMatch ctx e
    if !r.isOk then factsBad := factsBad.push s!"facts_match {u.short}: {repr r}"
  let globalEdge := { (recordEdge default) with
    key := "facts_global@facts", id := "facts_global",
    check := "facts_global", toNode := "facts", unit? := none }
  let globalResult ← checkFactsGlobal ctx globalEdge
  if !globalResult.isOk then factsBad := factsBad.push s!"facts_global: {repr globalResult}"
  if !factsBad.isEmpty then
    for f in factsBad do log := log.push s!"RESTAMP gate E09 FAIL: {f}"
    return (.fail, log, "refused, nothing written: E09 facts_match/facts_global did not pass")
  log := log.push s!"RESTAMP gate E09 PASS: facts_match {ctx.units.size}/{ctx.units.size}; facts_global 1/1"
  -- 7. Plan every record; any problem refuses the whole run.
  let mut plans : Array Plan := #[]
  let mut errs : Array String := #[]
  for u in ctx.units do
    match ← planRecord ctx u so.commit so.line so.owner with
    | .ok p => plans := plans.push p
    | .error e => errs := errs.push e
  if !errs.isEmpty then
    for e in errs do log := log.push s!"RESTAMP cannot stamp {e}"
    return (.fail, log, s!"refused, nothing written: {errs.size} record(s) cannot be stamped")
  -- 8. The bytes are still the signed ones.
  match ← treeSha256 tree with
  | .ok s =>
    if s != treeSha then
      return (.fail, log, "refused, nothing written: the tree changed while the gates ran")
  | .error e => return (.fail, log, s!"refused, nothing written: {e}")
  -- Write, then run E10 itself on every record; on any failure put every file back.
  let mut written : Array Plan := #[]
  let mut writeErr? : Option String := none
  for p in plans do
    if p.newText == p.oldText then continue
    try
      let tmp := tree / (p.rel ++ ".restamp-tmp")
      IO.FS.writeFile tmp p.newText
      IO.FS.rename tmp (tree / p.rel)
      written := written.push p
    catch e =>
      writeErr? := some s!"{p.rel}: {e}"
      break
  if let some e := writeErr? then
    let rErrs ← restore tree written
    return (.fail, log ++ rErrs, s!"write failed ({e}); every record put back as it was")
  let mut stale : Array String := #[]
  try
    for u in ctx.units do
      let r ← checkRecordStamps ctx (recordEdge u)
      if !r.isOk then stale := stale.push s!"{u.short}: {r.firstMsg}"
      match checkRecordSignoff (← IO.FS.readFile (tree / s!"review/I/{pad2 u.num}.toml")) so.owner with
      | .error e => stale := stale.push s!"{u.short}: {e}"
      | .ok () => pure ()
  catch e => stale := stale.push s!"E10 read-back: {e}"
  if !stale.isEmpty then
    let rErrs ← restore tree written
    for s in stale do log := log.push s!"RESTAMP E10 after writing: {s}"
    return (.fail, log ++ rErrs, "E10 not green after writing; every record put back as it was")
  let mut keyCounts : Array (String × Nat) := #[]
  for k in #["fingerprint", "commit", "lean", "text", "page", "lemmas", signoffKey, "verdict"] do
    keyCounts := keyCounts.push (k, (plans.filter (·.changes.contains k)).size)
  for p in plans do
    let what := if p.changes.isEmpty then "current" else String.intercalate " " p.changes.toList
    log := log.push s!"STAMP {p.unit.short} {what}"
  let after ← match ← treeSha256 tree with
    | .ok s => pure s
    | .error e => pure s!"? ({e})"
  log := log.push s!"RESTAMP tree_sha256 after {after}"
  let counts := String.intercalate ", " (keyCounts.toList.map fun (k, n) => s!"{k} {n}")
  return (.pass, log,
    s!"{plans.size} records stamped, {written.size} changed ({counts}); E10 green on all {plans.size}; sign-off {so.ruling}{if so.test then " (TEST)" else ""}")

def restampTree (o : Opts) : IO (Outcome × Array String × String) := restampImpl true o

/-- Test-only: single-proposition fixtures (`agreeTreeSinglePropFixture`, units not required to be 48). -/
def restampTreeFixture (o : Opts) : IO (Outcome × Array String × String) := restampImpl false o

def usageText : String :=
  "usage: v1 restamp TREE --signoff FILE [--work DIR] [--no-git] [--test]"

def runRestamp (args : List String) : IO UInt32 := do
  let mut o : Opts := { tree := "" }
  let mut haveTree := false
  let mut rest := args
  while !rest.isEmpty do
    match rest with
    | "--signoff" :: f :: xs => o := { o with signoff? := some f }; rest := xs
    | "--work" :: d :: xs => o := { o with work? := some d }; rest := xs
    | "--no-git" :: xs => o := { o with noGit := true }; rest := xs
    | "--test" :: xs => o := { o with test := true }; rest := xs
    | a :: xs =>
      if a.startsWith "-" || haveTree then
        return ← printSummary "restamp" .badInput s!"unexpected argument: {a}; {usageText}"
      o := { o with tree := a }
      haveTree := true
      rest := xs
    | [] => break
  if !haveTree then return ← printSummary "restamp" .badInput usageText
  let (oc, lines, detail) ← restampTree o
  for l in lines do IO.println l
  printSummary "restamp" oc detail

end V1.Restamp
