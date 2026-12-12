import V1.TagRelease
import V1.Controls.B04
import V1.Restamp

namespace V1.Tag
open V1 V1.Controls

structure CreateInputs where
  tree : System.FilePath
  evidence : System.FilePath
  policy : System.FilePath
  «at» : String
  remote : String
  heath? : Option System.FilePath := none
  work? : Option System.FilePath := none
  links? : Option System.FilePath := none
  fixtureMode : Bool := false

private def refused (key : String) (code : UInt32 := 1)
    (details : Array String := #[]) : UInt32 × Array String :=
  (code, details.push s!"TAGWRITE refused {key}")

def safeTag (tag : String) : Bool :=
  !tag.isEmpty && !tag.startsWith "-" && !tag.startsWith "." &&
    !containsSub tag ".." && !tag.endsWith ".lock" && tag.toList.all (fun c =>
      ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z') || ('0' ≤ c && c ≤ '9') ||
      c == '.' || c == '_' || c == '-')

/-- A bound covers the child and both output drains, including descendants holding a pipe open.
    All command records belong to createTag; this helper only owns an already spawned child. -/
private def waitGit (child : IO.Process.Child {stdin := .null, stdout := .piped, stderr := .piped})
    (limitMs : Nat) : IO ProcResult := do
  let outTask ← IO.asTask (IO.FS.Stream.ofHandle child.stdout).readBinToEnd .dedicated
  let errTask ← IO.asTask (IO.FS.Stream.ofHandle child.stderr).readBinToEnd .dedicated
  let start ← IO.monoMsNow
  let mut code? := none
  while true do
    if code?.isNone then
      if let some c ← child.tryWait then code? := some c
    if code?.isSome && (← IO.hasFinished outTask) && (← IO.hasFinished errTask) then
      let stdout := String.fromUTF8? (← IO.ofExcept outTask.get) |>.getD "<non-utf8 stdout>"
      let stderr := String.fromUTF8? (← IO.ofExcept errTask.get) |>.getD "<non-utf8 stderr>"
      return { exitCode := code?.getD 1, stdout, stderr }
    if (← IO.monoMsNow) - start >= limitMs then
      let _ ← killProcessGroup child.pid
      try child.kill catch _ => pure ()
      let _ ← try child.wait catch _ => pure procTimeoutExitCode
      return { exitCode := procTimeoutExitCode, stdout := "", stderr := "", timedOut := true }
    IO.sleep 15
  return { exitCode := 1, stdout := "", stderr := "" }

/-- Canonical all-ref lists: refuse malformed or duplicate entries, retain every unrelated ref. -/
def remoteRefs (txt : String) : Except String (Array String) := do
  let mut rows := #[]
  let mut names : Array String := #[]
  for line in txt.splitOn "\n" do
    if line.isEmpty then continue
    let [oid, name] := line.splitOn "\t" | throw "malformed remote ref"
    if !(oid.length == 40 || oid.length == 64) || !oid.toList.all isHexLower ||
        name.isEmpty || name.any Char.isWhitespace || names.contains name then throw "malformed remote ref"
    names := names.push name
    rows := rows.push line
  return sortStrs rows

private def refName (row : String) : String := (row.splitOn "\t")[1]!

private def refsDigest (rows : Array String) : String :=
  sha256Hex (String.join (rows.toList.map (· ++ "\n"))).toUTF8

/-- The one guarded writer. No tag or remote command can run before the release decision passes. -/
def createTag (ci : CreateInputs) : IO (UInt32 × Array String) := do
  let (gate, lines) ← tagRelease ci.tree
    { heath? := ci.heath?, evidence? := some ci.evidence, policy? := some ci.policy, at? := some ci.at,
      release? := some "v1", fixtureMode := ci.fixtureMode } ci.work? ci.links?
  if gate != .pass then return refused "gate_red" 1 lines
  try
    let reqTxt ← B05.readAt ci.evidence "release/tag-request.toml" "evidence/release/tag-request.toml"
    let req ← match reqTxt.bind B04.parseTagRequest with
      | .ok r => pure r
      | .error _ => return refused "request_malformed" 2
    let cfgTxt ← B05.readAt ci.policy "TAG-PATH.toml" "policy/TAG-PATH.toml"
    let cfg ← match cfgTxt.bind B04.parseTagPath with
      | .ok c => pure c
      | .error _ => return refused "request_malformed" 2
    if req.actor != cfg.owner then return refused "actor_not_owner"
    if !safeTag req.tag then return refused "request_malformed" 2
    match ← treeSha256 ci.tree with
    | .ok digest => if digest != req.tree then return refused "tree_unbound"
    | .error _ => return refused "tree_unbound"
    match ← Restamp.checkGitCommit ci.tree req.commit (some 60000) with
    | .ok _ => pure ()
    | .error msg =>
      let key := if msg.startsWith "timeout:" then "timeout:git_state"
        else if containsSub msg "git status is not clean" then "tree_dirty"
        else "head_differs"
      return refused key
    let env := #[("GIT_OPTIONAL_LOCKS", some "0"), ("GIT_TERMINAL_PROMPT", some "0")]
    let beforeChild ← IO.Process.spawn {
      cmd := "git", args := #["ls-remote", "--", ci.remote], cwd := some ci.tree, env := env,
      stdin := .null, stdout := .piped, stderr := .piped, setsid := true }
    let beforeRun ← waitGit beforeChild 180000
    if beforeRun.timedOut then return refused "timeout:before"
    if beforeRun.exitCode != 0 then return refused "readback_failed"
    let before ← match remoteRefs beforeRun.stdout with
      | .ok refs => pure refs
      | .error _ => return refused "readback_failed"
    let ref := "refs/tags/" ++ req.tag
    if before.any (fun row => refName row == ref || refName row == ref ++ "^{}") then
      return refused "tag_exists"
    let msg := s!"Stoicheia, Book I. v1 tag: GREEN on tree {String.ofList (req.tree.toList.take 12)}."
    -- Review G6 fix 02: no repository hook (reference-transaction, pre-push) runs inside the one guarded path, and
    -- no configured comment character can strip the fixed message (`--cleanup=whitespace` keeps every line).
    let tagRun ← try
      let tagChild ← IO.Process.spawn {
        cmd := "git", args := #["-c", "tag.gpgSign=false", "-c", "core.hooksPath=/dev/null", "tag", "-a",
          "--cleanup=whitespace", req.tag, req.commit, "-m", msg],
        cwd := some ci.tree, env := env, stdin := .null, stdout := .piped, stderr := .piped, setsid := true }
      waitGit tagChild 60000
    catch _ => pure { exitCode := 1, stdout := "", stderr := "" }
    if tagRun.timedOut then return refused "timeout:tag"
    if tagRun.exitCode != 0 then return refused "tag_failed"
    let pushRun ← try
      let pushChild ← IO.Process.spawn {
        cmd := "git", args := #["-c", "core.hooksPath=/dev/null", "push", "--no-follow-tags", "--", ci.remote,
          ref ++ ":" ++ ref], cwd := some ci.tree, env := env,
        stdin := .null, stdout := .piped, stderr := .piped, setsid := true }
      waitGit pushChild 180000
    catch _ => pure { exitCode := 1, stdout := "", stderr := "" }
    if pushRun.timedOut then return refused "timeout:push" 1 #[s!"TAGWRITE local tag {ref} remains"]
    if pushRun.exitCode != 0 then return refused "push_failed" 1 #[s!"TAGWRITE local tag {ref} remains"]
    let afterChild ← IO.Process.spawn {
      cmd := "git", args := #["ls-remote", "--", ci.remote], cwd := some ci.tree, env := env,
      stdin := .null, stdout := .piped, stderr := .piped, setsid := true }
    let afterRun ← waitGit afterChild 180000
    if afterRun.timedOut then return refused "timeout:readback"
    if afterRun.exitCode != 0 then return refused "readback_failed"
    let after ← match remoteRefs afterRun.stdout with
      | .ok refs => pure refs
      | .error _ => return refused "readback_failed"
    let added := after.filter (fun row => !before.contains row)
    if added.size != 2 || !(before.all after.contains) ||
        !(added.any (fun row => refName row == ref)) ||
        !(added.contains (req.commit ++ "\t" ++ ref ++ "^{}")) then return refused "readback_failed"
    return (0, #[s!"TAGWRITE remote before {refsDigest before} after {refsDigest after}"] ++
      added.map ("TAGWRITE new " ++ ·) ++ #[s!"TAGWRITE created {ref} -> {req.commit}"])
  catch _ => return refused "readback_failed"

def runCreateTag (args : List String) : IO UInt32 := do
  let usage := refused "usage" 2
  let mut rest := args
  let mut tree? : Option System.FilePath := none
  let mut flags : Array (String × String) := #[]
  let mut create := false
  while !rest.isEmpty do
    match rest with
    | "--create" :: xs =>
      if create then IO.println usage.2[0]!; return 2
      create := true
      rest := xs
    | flag :: value :: xs =>
      if #["--evidence", "--policy", "--at", "--remote", "--heath", "--work"].contains flag then
        if value.isEmpty || value.startsWith "--" || flags.any (·.1 == flag) then IO.println usage.2[0]!; return 2
        flags := flags.push (flag, value)
        rest := xs
      else if flag.startsWith "-" || tree?.isSome then IO.println usage.2[0]!; return 2
      else tree? := some flag; rest := value :: xs
    | [arg] =>
      if arg.startsWith "-" || tree?.isSome then IO.println usage.2[0]!; return 2
      tree? := some arg
      rest := []
    | [] => break
  let value := fun key => (flags.find? (·.1 == key)).map (·.2)
  let some tree := tree? | IO.println usage.2[0]!; return 2
  let some evidence := value "--evidence" | IO.println usage.2[0]!; return 2
  let some policy := value "--policy" | IO.println usage.2[0]!; return 2
  let some atTime := value "--at" | IO.println usage.2[0]!; return 2
  let some remote := value "--remote" | IO.println usage.2[0]!; return 2
  if !create || (V1.Chain.parseRfc3339 atTime).isNone then IO.println usage.2[0]!; return 2
  let (code, lines) ← createTag {
    tree, evidence := evidence, policy := policy, «at» := atTime, remote := remote,
    heath? := (value "--heath").map System.FilePath.mk, work? := (value "--work").map System.FilePath.mk }
  for line in lines do IO.println line
  return code

end V1.Tag
