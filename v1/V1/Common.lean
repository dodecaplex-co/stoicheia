import Base
import Base.Sha256

namespace V1

def procTimeoutExitCode : UInt32 := 124

inductive Outcome where
  | pass
  | fail
  | badInput
  | timeout (step : String)
  deriving Repr, BEq, DecidableEq

def Outcome.exitCode : Outcome → UInt32
  | .pass => 0
  | .fail => 1
  | .badInput => 2
  | .timeout _ => procTimeoutExitCode

def Outcome.label : Outcome → String
  | .pass => "PASS"
  | .fail => "FAIL"
  | .badInput => "BAD_INPUT"
  | .timeout step => if step.startsWith "timeout:" then step else s!"timeout:{step}"

def Outcome.isTimeout : Outcome → Bool
  | .timeout _ => true
  | _ => false

def Outcome.timeoutStep? : Outcome → Option String
  | .timeout step => some step
  | _ => none

inductive StepOutcome where
  | pass
  | fail (msg : String := "")
  | timeout (step : String) (msg : String := "")
  deriving Repr, BEq, DecidableEq, Inhabited

def StepOutcome.isPass : StepOutcome → Bool
  | .pass => true
  | _ => false

def StepOutcome.isFail : StepOutcome → Bool
  | .fail _ => true
  | _ => false

def StepOutcome.isTimeout : StepOutcome → Bool
  | .timeout _ _ => true
  | _ => false

theorem exitCode_pass_zero : Outcome.pass.exitCode = 0 := rfl
theorem exitCode_fail_one : Outcome.fail.exitCode = 1 := rfl
theorem exitCode_badInput_two : Outcome.badInput.exitCode = 2 := rfl
theorem exitCode_timeout_124 (s : String) : (Outcome.timeout s).exitCode = 124 := rfl

def printSummary (cmd : String) (o : Outcome) (detail : String) : IO UInt32 := do
  IO.println s!"v1 {cmd}: {o.label}: {detail}"
  return o.exitCode

def eprintln (msg : String) : IO Unit := do
  (← IO.getStderr).putStrLn msg

def pad2 (n : Nat) : String :=
  if n < 10 then "0" ++ toString n else toString n

def isHexLower (c : Char) : Bool :=
  ('0' ≤ c && c ≤ '9') || ('a' ≤ c && c ≤ 'f')

def isHexLower64 (s : String) : Bool :=
  s.length == 64 && s.toList.all isHexLower

theorem isHexLower64_len {s : String} (h : isHexLower64 s = true) : s.length = 64 := by
  simp only [isHexLower64, Bool.and_eq_true, beq_iff_eq] at h
  exact h.1

def trimStr (s : String) : String :=
  s.trimAscii.toString

def splitNonEmptyLines (s : String) : Array String :=
  ((s.replace "\r\n" "\n").splitOn "\n").toArray.map trimStr |>.filter (!·.isEmpty)

def sortStrs (xs : Array String) : Array String :=
  xs.qsort (· < ·)

def isPathDir (p : System.FilePath) : IO Bool := do
  try
    let m ← p.metadata
    return m.type == .dir
  catch _ => return false

def isRegularFile (p : System.FilePath) : IO Bool := do
  try
    let m ← p.symlinkMetadata
    return m.type == .file
  catch _ => return false

def isSymlinkPath (p : System.FilePath) : IO Bool := do
  try
    let m ← p.symlinkMetadata
    return m.type == .symlink
  catch _ => return false

/-- Resolve a canonical path below a selected tree without following any child symlink.
    The selected root may itself be an alias. Special files are never opened. -/
def checkedTreePath (tree : System.FilePath) (rel : String) : IO System.FilePath := do
  let root ← IO.FS.realPath tree
  if rel.isEmpty then return root
  let parts := (rel.splitOn "/").toArray
  if (System.FilePath.mk rel).isAbsolute || rel.contains '\\' || rel.contains '\x00' ||
      parts.any (fun s => s.isEmpty || s == "." || s == ".." || s == ".v1-inputs") then
    throw (IO.userError s!"{rel}: invalid tree path")
  let mut p := root
  for i in [:parts.size] do
    p := p / parts[i]!
    let m ← p.symlinkMetadata
    if i + 1 < parts.size then
      if m.type != .dir then throw (IO.userError s!"{rel}: unsafe parent")
    else if m.type != .file && m.type != .dir then
      throw (IO.userError s!"{rel}: not a regular file or directory")
  return p

def checkedTreeDir (tree : System.FilePath) (rel : String) : IO Bool := do
  try return (← (← checkedTreePath tree rel).symlinkMetadata).type == .dir
  catch _ => return false

def readTreeBytes (tree : System.FilePath) (rel : String) : IO ByteArray := do
  let p ← checkedTreePath tree rel
  let m ← p.symlinkMetadata
  if m.type != .file then throw (IO.userError s!"{rel}: not a regular file")
  let size := m.byteSize.toNat
  if size > 16777216 then throw (IO.userError s!"{rel}: over 16 MiB")
  let bytes ← IO.FS.withFile p .read fun h => h.read (size + 1).toUSize
  if bytes.size != size then throw (IO.userError s!"{rel}: short or changed read")
  return bytes

def readTreeUtf8 (tree : System.FilePath) (rel : String) : IO (Except String String) := do
  try
    let bytes ← readTreeBytes tree rel
    let some txt := String.fromUTF8? bytes | return .error s!"{rel}: invalid UTF-8"
    return .ok txt
  catch e => return .error s!"{rel}: {e}"

def defaultSkipDirs : List String :=
  [".git", ".lake", ".v1-work", ".test-work"]

def checkerRootSkipDirs : List String :=
  ["v1"]

private partial def walkRelLoop (root : System.FilePath) (rel : String)
    (skipDirs skipRootDirs : List String) (acc : Array String) : IO (Array String) := do
  let dir := if rel.isEmpty then root else root / rel
  let entries ← dir.readDir
  let mut out := acc
  for entry in entries do
    let name := entry.fileName
    if skipDirs.contains name || (rel.isEmpty && skipRootDirs.contains name) then
      continue
    let childRel := if rel.isEmpty then name else rel ++ "/" ++ name
    let m ← entry.path.symlinkMetadata
    match m.type with
    | .dir =>
      out ← walkRelLoop root childRel skipDirs skipRootDirs out
    | .file =>
      if name != ".DS_Store" then
        out := out.push childRel
    | _ => pure ()
  return out

def walkRegularFiles (root : System.FilePath)
    (skipDirs : List String := defaultSkipDirs)
    (skipRootDirs : List String := []) : IO (Array String) := do
  let files ← walkRelLoop root "" skipDirs skipRootDirs #[]
  return sortStrs files

inductive WalkEntryKind where
  | file | symlink | other
  deriving Repr, BEq, DecidableEq

private partial def walkRelEntriesLoop (root : System.FilePath) (rel : String)
    (skipDirs skipRootDirs : List String) (includeMetadataFiles : Bool) (acc : Array (String × WalkEntryKind)) :
    IO (Array (String × WalkEntryKind)) := do
  let dir := if rel.isEmpty then root else root / rel
  let entries ← dir.readDir
  let mut out := acc
  for entry in entries do
    let name := entry.fileName
    if skipDirs.contains name || (rel.isEmpty && skipRootDirs.contains name) then
      continue
    let childRel := if rel.isEmpty then name else rel ++ "/" ++ name
    let m ← entry.path.symlinkMetadata
    match m.type with
    | .dir =>
      out ← walkRelEntriesLoop root childRel skipDirs skipRootDirs includeMetadataFiles out
    | .file =>
      if includeMetadataFiles || name != ".DS_Store" then
        out := out.push (childRel, .file)
    | .symlink =>
      out := out.push (childRel, .symlink)
    | .other =>
      out := out.push (childRel, .other)
  return out

def walkTreeEntries (root : System.FilePath)
    (skipDirs : List String := defaultSkipDirs)
    (skipRootDirs : List String := []) (includeMetadataFiles : Bool := false) : IO (Array (String × WalkEntryKind)) := do
  let entries ← walkRelEntriesLoop root "" skipDirs skipRootDirs includeMetadataFiles #[]
  return entries.qsort (fun a b => a.1 < b.1)

private def resolveLexicalOrReal (p : System.FilePath) : IO String := do
  let abs ← try
      IO.FS.realPath p
    catch _ =>
      let cwd ← IO.currentDir
      let joined := if p.isAbsolute then p else cwd / p
      match joined.parent with
      | some par =>
        let rPar ← try IO.FS.realPath par catch _ => pure par
        pure (rPar / (joined.fileName.getD ""))
      | none => pure joined
  let mut parts : Array String := #[]
  for seg in abs.toString.splitOn "/" do
    if seg.isEmpty || seg == "." then continue
    if seg == ".." then
      if !parts.isEmpty then parts := parts.pop
    else
      parts := parts.push seg
  return "/" ++ String.intercalate "/" parts.toList

private def isSameOrPrefixPath (parent child : String) : Bool :=
  parent == child || child.startsWith (if parent == "/" then "/" else parent ++ "/")

def workOverlapsTree (tree work : System.FilePath) : IO Bool := do
  let rt ← resolveLexicalOrReal tree
  let rw ← resolveLexicalOrReal work
  if rt == rw then return true
  if isSameOrPrefixPath rw rt then return true
  if isSameOrPrefixPath rt rw then
    let v1Work := if rt == "/" then "/.v1-work" else rt ++ "/.v1-work"
    return !(isSameOrPrefixPath v1Work rw)
  return false

def pathsOverlapOrSame (a b : System.FilePath) : IO Bool := do
  let ra ← resolveLexicalOrReal a
  let rb ← resolveLexicalOrReal b
  return isSameOrPrefixPath ra rb || isSameOrPrefixPath rb ra

partial def removePathRec (p : System.FilePath) : IO Unit := do
  let exists_ ← try
    let _ ← p.symlinkMetadata
    pure true
  catch _ => pure false
  if !exists_ then return
  let m ← p.symlinkMetadata
  if m.type == .dir then
    for entry in ← p.readDir do
      removePathRec entry.path
    IO.FS.removeDir p
  else
    IO.FS.removeFile p

def copyFileBytes (src dst : System.FilePath) : IO Unit := do
  if let some parent := dst.parent then
    IO.FS.createDirAll parent
  let bytes ← IO.FS.readBinFile src
  IO.FS.writeBinFile dst bytes

/-- Mirror regular files, excluding checker and work folders, while preserving .lake and facts.json.
    Build staging opts into excluding fixture inputs and removing their stale workspace copy.
    Fixture-tree copies retain .v1-inputs by default. Only changed bytes are rewritten. -/
def syncTreeToWork (src dst : System.FilePath)
    (skipRootDirs : List String := checkerRootSkipDirs)
    (skipFixtureInputs : Bool := false) : IO Unit := do
  IO.FS.createDirAll dst
  if skipFixtureInputs then
    -- A reused workspace may have been staged by an older checker.
    removePathRec (dst / ".v1-inputs")
  let skips := if skipFixtureInputs then ".v1-inputs" :: defaultSkipDirs else defaultSkipDirs
  let srcFiles ← walkRegularFiles src skips skipRootDirs
  let mut keep : Std.HashSet String := {}
  for rel in srcFiles do
    keep := keep.insert rel
    let sp := src / rel
    let dp := dst / rel
    let sBytes ← IO.FS.readBinFile sp
    let needWrite ← if ← isRegularFile dp then
        let dBytes ← IO.FS.readBinFile dp
        pure (sBytes != dBytes)
      else pure true
    if needWrite then
      if let some parent := dp.parent then IO.FS.createDirAll parent
      IO.FS.writeBinFile dp sBytes
  if ← isPathDir dst then
    let dstFiles ← walkRegularFiles dst skips skipRootDirs
    for rel in dstFiles do
      if rel != "facts.json" && rel != ".v1-graph.json" && rel != ".v1-lean-hash" && !keep.contains rel then
        removePathRec (dst / rel)

def findToolchainBin : IO (Option String) := do
  if let some b ← IO.getEnv "V1_TOOLCHAIN_BIN" then
    if ← isPathDir b then return some b
  if let some pathEnv ← IO.getEnv "PATH" then
    for dir in pathEnv.splitOn ":" do
      if !dir.isEmpty && (← isRegularFile (System.FilePath.mk dir / "lake")) then
        return some dir
  if let some home ← IO.getEnv "HOME" then
    let tc := System.FilePath.mk home / ".elan" / "toolchains" / "leanprover--lean4---v4.35.0" / "bin"
    if ← isRegularFile (tc / "lake") then return some tc.toString
    let elanBin := System.FilePath.mk home / ".elan" / "bin"
    if ← isRegularFile (elanBin / "lake") then return some elanBin.toString
  return none

def resolveTool (name : String) : IO String := do
  if let some dir ← findToolchainBin then
    let cand := System.FilePath.mk dir / name
    if ← isRegularFile cand then return cand.toString
  return name

def toolEnv : IO (Array (String × Option String)) := do
  match ← findToolchainBin with
  | none => return #[]
  | some dir =>
    let cur := (← IO.getEnv "PATH").getD ""
    let next := if cur.isEmpty then dir else dir ++ ":" ++ cur
    return #[("PATH", some next)]

def cleanToolEnv : IO (Array (String × Option String)) := do
  return (← toolEnv) ++ #[("LEAN_PATH", none), ("LEAN_SRC_PATH", none)]

def canonTreeRelPath (raw : String) : Except String String := do
  let s := trimStr raw
  if s.isEmpty then
    throw "empty tree-relative path"
  if s.contains '\x00' then
    throw s!"invalid NUL byte in path '{raw}'"
  let normSep := s.replace "\\" "/"
  if normSep.startsWith "/" then
    throw s!"absolute path not allowed: '{raw}'"
  if normSep.length >= 2 && (normSep.toList.getD 1 ' ') == ':' then
    throw s!"drive-qualified path not allowed: '{raw}'"
  let mut parts : Array String := #[]
  for seg in normSep.splitOn "/" do
    if seg.isEmpty || seg == "." then continue
    if seg == ".." then
      if parts.isEmpty then
        throw s!"path escapes tree root: '{raw}'"
      parts := parts.pop
    else
      parts := parts.push seg
  if parts.isEmpty then
    throw s!"empty canonical tree-relative path: '{raw}'"
  return String.intercalate "/" parts.toList

def verifyPathUnderTree (tree : System.FilePath) (canonRel : String) : IO (Except String System.FilePath) := do
  let p := tree / canonRel
  if !(← isRegularFile p) then
    return .error s!"missing file: {canonRel}"
  let rTree ← resolveLexicalOrReal tree
  let rFile ← resolveLexicalOrReal p
  if !isSameOrPrefixPath rTree rFile then
    return .error s!"file escapes tree root: {canonRel}"
  return .ok p

structure ProcResult where
  exitCode : UInt32
  stdout : String
  stderr : String
  timedOut : Bool := false
  deriving Repr, BEq, Inhabited

def defaultProcTimeoutMs : Nat := 300000

abbrev StepTimeouts := Std.HashMap String Nat

/-- Deadlines depend only on explicit run options and the checker default. -/
def resolveProcTimeoutMs (timeoutMs? : Option Nat := none) : IO Nat :=
  pure (timeoutMs?.getD defaultProcTimeoutMs)

def resolveStepTimeoutMs (step : String) (timeoutMs? : Option Nat := none)
    (stepTimeouts : StepTimeouts := {}) : IO Nat :=
  pure ((stepTimeouts[step]?).getD (timeoutMs?.getD defaultProcTimeoutMs))

def hasExplicitStepTimeout (step : String) (timeoutMs? : Option Nat := none)
    (stepTimeouts : StepTimeouts := {}) : IO Bool :=
  pure (stepTimeouts.contains step || timeoutMs?.isSome)

def killProcessGroup (pid : UInt32) (killCmd : String := "/bin/kill") : IO (Option String) := do
  if pid == 0 || pid == 1 then
    return some s!"process-group cleanup refused unsafe pgid -{pid}"
  let pgidStr := s!"-{pid}"
  try
    let r ← IO.Process.output { cmd := killCmd, args := #["-KILL", "--", pgidStr] }
    if r.exitCode == 0 then
      return none
    let msg := trimStr (r.stderr ++ " " ++ r.stdout)
    let low := msg.toLower
    if (low.splitOn "no such process").length > 1 || (low.splitOn "esrch").length > 1 then
      return none
    return some s!"process-group cleanup failed (exit {r.exitCode}): {msg}"
  catch e =>
    return some s!"process-group cleanup error invoking {killCmd}: {e}"

def runProcTimed (cmd : String) (args : Array String) (cwd : Option System.FilePath := none)
    (extraEnv : Array (String × Option String) := #[])
    (timeoutMs? : Option Nat := none)
    (killCmd : String := "/bin/kill") : IO ProcResult := do
  let limitMs ← resolveProcTimeoutMs timeoutMs?
  -- Test workers may be SIGKILLed while a nested step owns a separate session.
  -- An inherited read pipe lets a tiny supervisor notice the death of its IO
  -- owner and kill its entire step group. Each further timed step has its own
  -- pipe, so ownership propagates even through nested setsid calls.
  let owned := (← IO.getEnv "V1_TEST_OWNED_STEPS") == some "1"
  let supervisor := String.intercalate "\n" [
    "exec 3<&0",
    -- Do not retain the output pipes. Remain alive after the command exits:
    -- its background children can still hold the pipes the owner is draining.
    "( IFS= read -r ignored <&3; /bin/kill -KILL -- -$$ ) <&3 >/dev/null 2>&1 &",
    "\"$@\" </dev/null 3<&-"
  ]
  let child ← IO.Process.spawn {
    cmd := if owned then "/bin/sh" else cmd
    args := if owned then #["-c", supervisor, "v1-owned-step", cmd] ++ args else args
    cwd := cwd
    env := extraEnv
    stdin := if owned then .piped else .null
    stdout := .piped
    stderr := .piped
    setsid := true
  }
  let outTask ← IO.asTask (IO.FS.Stream.ofHandle child.stdout).readBinToEnd .dedicated
  let errTask ← IO.asTask (IO.FS.Stream.ofHandle child.stderr).readBinToEnd .dedicated
  let startMs ← IO.monoMsNow
  let mut exitCode? : Option UInt32 := none
  let mut timedOut := false
  let mut cleanupErr? : Option String := none
  while true do
    if limitMs == 0 then
      timedOut := true
      cleanupErr? ← killProcessGroup child.pid killCmd
      try child.kill catch _ => pure ()
      let _ ← try child.wait catch _ => pure procTimeoutExitCode
      break
    if exitCode?.isNone then
      if let some c ← child.tryWait then
        exitCode? := some c
    let outDone ← IO.hasFinished outTask
    let errDone ← IO.hasFinished errTask
    if exitCode?.isSome && outDone && errDone then
      break
    let nowMs ← IO.monoMsNow
    if nowMs - startMs >= limitMs then
      timedOut := true
      cleanupErr? ← killProcessGroup child.pid killCmd
      if exitCode?.isNone then
        try child.kill catch _ => pure ()
        let _ ← try child.wait catch _ => pure procTimeoutExitCode
      break
    IO.sleep 15
  if timedOut then
    let mut drainTries := 0
    while drainTries < 5 && !((← IO.hasFinished outTask) && (← IO.hasFinished errTask)) do
      IO.sleep 15
      drainTries := drainTries + 1
    let outStr ← if ← IO.hasFinished outTask then
        match outTask.get with
        | .ok b => pure (String.fromUTF8? b |>.getD "<non-utf8 stdout>")
        | .error _ => pure ""
      else pure ""
    let errBase ← if ← IO.hasFinished errTask then
        match errTask.get with
        | .ok b => pure (String.fromUTF8? b |>.getD "<non-utf8 stderr>")
        | .error _ => pure ""
      else pure ""
    let errStr := match cleanupErr? with
      | none => errBase
      | some ce => if errBase.isEmpty then ce else errBase ++ "\n" ++ ce
    return { exitCode := procTimeoutExitCode, stdout := outStr, stderr := errStr, timedOut := true }
  else
    let outBytes ← IO.ofExcept outTask.get
    let errBytes ← IO.ofExcept errTask.get
    let outStr := String.fromUTF8? outBytes |>.getD "<non-utf8 stdout>"
    let errStr := String.fromUTF8? errBytes |>.getD "<non-utf8 stderr>"
    return { exitCode := exitCode?.getD 1, stdout := outStr, stderr := errStr, timedOut := false }

def runProc (cmd : String) (args : Array String) (cwd : Option System.FilePath := none)
    (extraEnv : Array (String × Option String) := #[])
    (timeoutMs? : Option Nat := none) : IO (UInt32 × String × String) := do
  let r ← runProcTimed cmd args cwd extraEnv timeoutMs?
  if r.timedOut then
    let msg := s!"timeout: {cmd} exceeded time limit"
    let err := if r.stderr.isEmpty then msg else r.stderr ++ "\n" ++ msg
    return (procTimeoutExitCode, r.stdout, err)
  return (r.exitCode, r.stdout, r.stderr)

def defaultWorkDir (tree : System.FilePath) : IO System.FilePath := do
  let resolved ← try IO.FS.realPath tree catch _ => pure tree
  let hash := String.ofList ((Base.Sha256.digest resolved.toString.toUTF8).toList.take 12)
  match ← IO.getEnv "V1_WORK" with
  | some base => return System.FilePath.mk base / hash
  | none => return (← IO.currentDir) / ".v1-work" / hash

def treeSha256 (tree : System.FilePath) : IO (Except String String) := do
  if !(← isPathDir tree) then return .error s!"not a directory: {tree}"
  let files ← walkRegularFiles tree defaultSkipDirs checkerRootSkipDirs
  let mut manifest := ""
  for rel in files do
    let bytes ← IO.FS.readBinFile (tree / rel)
    let dig := Base.Sha256.digest bytes
    manifest := manifest ++ dig ++ "  " ++ rel ++ "\n"
  return .ok (Base.Sha256.digest manifest.toUTF8)

def readUtf8File (p : System.FilePath) : IO (Except String String) := do
  try
    let b ← IO.FS.readBinFile p
    match String.fromUTF8? b with
    | some s => return .ok s
    | none => return .error s!"invalid UTF-8: {p}"
  catch e => return .error s!"cannot read {p}: {e}"

def parseJsonStr (s : String) : Except String Base.Value :=
  match Base.Json.loads (Base.str s) with
  | .ok v => .ok v
  | .error e => .error s!"JSON error ({e.name}): {e.text}"

def parseTomlStr (s : String) : Except String Base.Value :=
  match Base.Toml.loads (Base.str s) with
  | .ok v => .ok v
  | .error e => .error s!"TOML error ({e.name}): {e.text}"

def valDict? : Base.Value → Option (Array (String × Base.Value))
  | .dict o => some (o.map fun (k, v) => (Base.text k, v))
  | _ => none

def valList? : Base.Value → Option (Array Base.Value)
  | .list xs => some xs
  | _ => none

def valStr? : Base.Value → Option String
  | .str s => some (Base.text s)
  | _ => none

def valField? (v : Base.Value) (k : String) : Option Base.Value :=
  Base.Value.get? v (Base.str k)

def valFieldStr? (v : Base.Value) (k : String) : Option String :=
  valField? v k >>= valStr?

def endsWithAny (s : String) (suffixes : List String) : Bool :=
  suffixes.any fun suf => s.endsWith suf

end V1
