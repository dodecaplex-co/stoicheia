import V1.Controls.B09
import V1.Controls.A59

/-!
The owner runs this command locally. The input name is held in memory and in the one
release-notes line only. Errors deliberately discard exception messages and parser diagnostics.
The fixture entry differs only in CoreIn.load's unit requirement; no CLI flag selects it.
-/
namespace V1.Signoff
open V1 V1.Chain V1.Controls V1.Controls.B08

structure Opts where
  tree : System.FilePath
  evidence : System.FilePath
  policy : System.FilePath
  ruling : String
  atTime : String
  deriving Inhabited

/-- Parse the entire command before opening any file or touching stdin. Never echo arguments. -/
def parseArgs (args : List String) : Except String Opts := do
  let mut tree? : Option String := none
  let mut flags : Array (String × String) := #[]
  let mut rest := args
  while !rest.isEmpty do
    let arg := rest.head!
    rest := rest.tail!
    if #["--evidence", "--policy", "--ruling", "--at"].contains arg then
      if flags.any (·.1 == arg) || rest.isEmpty then throw "usage"
      let value := rest.head!
      rest := rest.tail!
      if value.isEmpty || value.startsWith "--" then throw "usage"
      flags := flags.push (arg, value)
    else
      if arg.isEmpty || arg.startsWith "-" || tree?.isSome then throw "usage"
      tree? := some arg
  let some tree := tree? | throw "usage"
  if flags.size != 4 then throw "usage"
  let value := fun k => ((flags.find? (·.1 == k)).map (·.2)).getD ""
  let ruling := value "--ruling"
  let digits := String.ofList (ruling.toList.drop 1)
  if !ruling.startsWith "R" || digits.isEmpty || !digits.toList.all Char.isDigit then throw "usage"
  let atTime := value "--at"
  if (parseRfc3339 atTime).isNone then throw "usage"
  return { tree := tree, evidence := value "--evidence", policy := value "--policy", ruling, atTime }

structure Result where
  code : UInt32 := 1
  key : String
  summary? : Option String := none
  deriving Inhabited

private def refused (key : String) (code : UInt32 := 1) : Result := { code, key }

/-- Read-only work is time-bounded. A timed-out task cannot reach the transaction or print.
    Blocking stdin runs on a dedicated thread; it has no filesystem capability in this code. -/
private def bounded {α : Type} (action : IO (Except String α)) (limitMs : Nat := 60000) :
    IO (Except String α) := do
  let task ← IO.asTask action .dedicated
  let start ← IO.monoMsNow
  while !(← IO.hasFinished task) do
    if (← IO.monoMsNow) - start >= limitMs then
      IO.cancel task
      return .error "timeout"
    IO.sleep 2
  match task.get with
  | .ok value => return value
  | .error _ => return .error "input_unreadable"

private def entryExists (p : System.FilePath) : IO Bool := do
  return (← p.symlinkMetadata.toBaseIO).isOk

private def shortSha (b : ByteArray) : String :=
  String.ofList ((Base.Sha256.digest b).toList.take 16)

/-- The bytes of both inputs, including comments and line endings, are the owner's grant target. -/
def wordGrant (notes policy : ByteArray) : String :=
  "signoff-name:RELEASE-NOTES.md:" ++ shortSha notes ++ ":" ++ shortSha policy

private def authorize (o : Opts) : IO (Except String (ByteArray × ByteArray)) := do
  let inp := { (default : CoreIn) with tree := o.tree, policy? := some o.policy, at? := some o.atTime }
  let auth ← match ← inp.authority with
    | .ok a => pure a
    | .error _ => return .error "no_word"
  let notes ← match ← checkedBytes o.tree "RELEASE-NOTES.md" "RELEASE-NOTES.md" with
    | .ok b => pure b
    | .error _ => return .error "no_word"
  let policy ← match ← checkedBytes o.policy "READ-COPY.toml" "policy/READ-COPY.toml" with
    | .ok b => pure b
    | .error _ => return .error "no_word"
  let number := (String.ofList (o.ruling.toList.drop 1)).toNat?.getD 0
  if !(o.ruling == "R511" || number > 511) || !(auth.grants (wordGrant notes policy)).contains o.ruling then
    return .error "no_word"
  return .ok (notes, policy)

/-- One newline is transport, never part of the name. Check before normalization or interpolation. -/
def validateName (p : A59.ReadCopyPolicy) (input : String) : Except String String := do
  let name := if input.endsWith "\n" then String.ofList input.toList.dropLast else input
  let reason ← if name.isEmpty then pure "empty"
    else if name.contains '\n' then pure "more_lines"
    else if name.length > 4096 then pure "too_long"
    else if name.any (fun c => c.toNat < 32 || (c.toNat >= 127 && c.toNat <= 159)) then pure "control"
    else if name.contains '"' || name.contains '\'' then pure "quote"
    else if name.contains '\\' then pure "backslash"
    else if name.contains '`' then pure "backtick"
    else if containsSub name p.pre || containsSub name p.post || containsSub name p.placeholder then pure "delimiter"
    else if B09.placeholder name then pure "placeholder"
    else return name
  throw ("name_refused:" ++ reason)

/-- Bounded memory even for an unending input. UTF-8 needs at most four bytes per character. -/
def readName (stream : IO.FS.Stream) : IO (Except String String) := do
  let mut bytes := ByteArray.empty
  for _ in [:18] do
    let chunk ← stream.read 1024
    bytes := bytes ++ chunk
    if bytes.size > 16385 then return .error "name_refused:too_long"
    if chunk.isEmpty then
      return match String.fromUTF8? bytes with
        | some s => .ok s
        | none => .error "name_refused:control"
  return .error "name_refused:too_long"

private def occurs (name normalized : String) (bytes : ByteArray) : Bool :=
  B09.containsBytes bytes name.toUTF8 || B09.containsBytes bytes normalized.toUTF8

private def elsewhere (inp : CoreIn) (name normalized : String) : IO (Except String Unit) := do
  -- Observe names in filenames in the same cut walk, before the existing canonical
  -- input reader rejects whitespace in a filename. Core's default visitor is empty.
  let pathCheck := fun path =>
    let anchor := B09.privatePath name normalized path
    if anchor != path then
      some (fail "name_elsewhere" anchor "name occurs in a cut path")
    else none
  let all ← match ← B09.readCutEntries inp pathCheck with
    | .ok entries => pure entries
    | .error f => return .error (if f.key.startsWith "name_elsewhere:" then f.key else "input_unreadable:public-cut/files")
  for (path, bytes) in all do
    if occurs name normalized bytes then
      return .error ("name_elsewhere:" ++ B09.privatePath name normalized path)
  let some ed := inp.evidence? | return .error "input_unreadable:readset"
  let root := ed / "reads/folders/book-I"
  if !(← isPathDir root) then return .error "input_unreadable:readset"
  let entries ← walkTreeEntries root [] [] true
  for (path, kind) in entries do
    if kind != .file then return .error "input_unreadable:readset"
    let anchor := "readset/" ++ path
    let safeAnchor := B09.privatePath name normalized anchor
    if safeAnchor != anchor then
      return .error ("name_in_readset:" ++ safeAnchor)
    let bytes ← match ← checkedBytes root path "readset" with
      | .ok b => pure b
      | .error _ => return .error "input_unreadable:readset"
    if occurs name normalized bytes then
      return .error ("name_in_readset:" ++ B09.privatePath name normalized anchor)
  return .ok ()

/-- TOML encoding is for policy delimiters only; the name never reaches a serializer. -/
private def quoted (s : String) : String := (Lean.Json.str s).compress

/-- B-09's digest-only approval form. Also the form N1's at-act validator should consume. -/
def approvalText (o : Opts) (p : A59.ReadCopyPolicy) (sha : String) : String :=
  "ruling = " ++ quoted o.ruling ++ "\n" ++
  (if o.ruling == "R511" then "" else "supersedes = \"R511\"\n") ++
  "attested_by = \"owner\"\ngiven_at = " ++ quoted o.atTime ++
  "\nname_sha256 = " ++ quoted sha ++ "\n[[line]]\npath = \"RELEASE-NOTES.md\"\nprefix = " ++
  quoted p.pre ++ "\nsuffix = " ++ quoted p.post ++ "\n"

/-- Five columns only. The captain supplies the sixth (reviewed) column in the policy. -/
def allowRow (line : String) : String :=
  "signoff\tRELEASE-NOTES.md\tname\t" ++ Base.Sha256.digest line.toUTF8 ++ "\towner signoff\n"

/-- Exclusive creation in the target's directory, then rename; no staging name contains user input. -/
private def atomicWrite (target : System.FilePath) (bytes : ByteArray) : IO Unit := do
  let parent := target.parent.getD "."
  let mut chosen : Option (System.FilePath × IO.FS.Handle) := none
  for _ in [:32] do
    let nonce ← IO.rand 0 18446744073709551615
    let path := parent / s!".signoff-{nonce}.tmp"
    let handle? ← (IO.FS.Handle.mk path .writeNew).toBaseIO
    if let .ok handle := handle? then
      chosen := some (path, handle)
      break
  let some (path, handle) := chosen | throw (IO.userError "staging_failed")
  try
    IO.setAccessRights path { user := { read := true, write := true } }
    handle.write bytes
    handle.flush
    IO.FS.rename path target
  finally
    if ← entryExists path then IO.FS.removeFile path

private def postcheck (inp : CoreIn) (p : A59.ReadCopyPolicy) (oldText beforeSha : String) :
    IO (Except String CoreOut) := do
  let current ← match ← checkedText inp.tree "RELEASE-NOTES.md" "RELEASE-NOTES.md" with
    | .ok s => pure s
    | .error _ => return .error "readcopy_differs"
  if (A59.anonymousText p current).toOption != some oldText then return .error "readcopy_differs"
  if (← A59.readCopySha inp p).toOption != some beforeSha then return .error "readcopy_differs"
  let result ← B09.core inp
  if !result.timeouts.isEmpty then return .error "b09_red:timeout"
  if let some f := result.findings.find? (·.key != "not_excused:RELEASE-NOTES.md") then
    return .error ("b09_red:" ++ f.key)
  return .ok result

private structure Transaction where
  wroteNotes : Bool := false
  wroteApproval : Bool := false
  wroteRow : Bool := false
  committed : Bool := false

private def inputError (key : String) : String :=
  if #["timeout", "input_unreadable", "name_refused:too_long", "name_refused:control"].contains key then key
  else "input_unreadable"

private def privateFindingKey (name normalized key : String) : String :=
  match key.splitOn ":" with
  | "b09_red" :: cause :: anchors =>
    String.intercalate ":" (["b09_red", cause] ++ anchors.map (B09.privatePath name normalized))
  | _ => key

private def writeImpl (o : Opts) (input : IO (Except String String)) (fixtureMode : Bool) : IO Result := do
  let approval := o.evidence / "signoff/APPROVAL.toml"
  let row := o.evidence / "signoff/SCAN-ALLOW.row"
  if (← entryExists approval) || (← entryExists row) then return refused "approval_exists"
  let authorizedBytes ← match ← bounded (authorize o) with
    | .ok b => pure b
    | .error k => return refused k
  let (oldBytes, policyBytes) := authorizedBytes
  let loadOpts : InputOpts := {
    evidence? := some o.evidence
    policy? := some o.policy
    at? := some o.atTime
    fixtureMode := fixtureMode }
  let inp ← match ← bounded (do
      return (← CoreIn.load o.tree loadOpts).mapError (fun _ => "input_refused")) with
    | .ok inp => pure inp
    | .error k => return refused k
  let p ← match ← bounded (do return (← A59.readCopyPolicy inp).mapError (fun _ => "readcopy_policy")) with
    | .ok p => pure p
    | .error k => return refused k
  if p.sha != Base.Sha256.digest policyBytes then return refused "no_word"
  let some oldText := String.fromUTF8? oldBytes | return refused "line_absent"
  let lines := (oldText.splitOn "\n").toArray
  let ready := p.pre ++ p.placeholder ++ p.post
  let exact := lines.filter (· == ready)
  if exact.isEmpty then return refused "line_absent"
  if exact.size != 1 || (lines.filter (B09.lineMatch p.pre p.post)).size != 1 then
    return refused "line_ambiguous"
  let raw ← match ← bounded input with
    | .ok text => pure text
    | .error k => return refused (inputError k)
  let name ← match validateName p raw with
    | .ok name => pure name
    | .error k => return refused k
  let normalized := B09.nfc name
  let sha := Base.Sha256.digest normalized.toUTF8
  match ← bounded (elsewhere inp name normalized) with
  | .error k => return refused k
  | .ok _ => pure ()
  let beforeSha ← match ← bounded (do return (← A59.readCopySha inp p).mapError (fun _ => "readcopy_differs")) with
    | .ok sha => pure sha
    | .error k => return refused k
  let newLine := p.pre ++ name ++ p.post
  let newText := String.intercalate "\n" ((lines.map (fun l => if l == ready then newLine else l)).toList)
  if (A59.anonymousText p newText).toOption != some oldText then return refused "readcopy_differs"
  -- Check the inputs again immediately before the first mutation.
  match ← bounded (authorize o) with
  | .error k => return refused k
  | .ok current => if current != authorizedBytes then return refused "no_word"
  if (← entryExists approval) || (← entryExists row) then return refused "approval_exists"
  let signoffDir := o.evidence / "signoff"
  let hadDir ← entryExists signoffDir
  -- A finally handler closes over the original local variables in Lean. An IO.Ref
  -- records completed mutations even when a return or exception leaves the body.
  let transaction ← IO.mkRef ({} : Transaction)
  try
    atomicWrite (o.tree / "RELEASE-NOTES.md") newText.toUTF8
    transaction.modify fun t => { t with wroteNotes := true }
    -- Check the read-copy invariant before emitting any evidence.
    let same ← bounded (do
      return (← A59.readCopySha inp p).mapError (fun _ => "readcopy_differs"))
    if same.toOption != some beforeSha then return refused "readcopy_differs"
    if !hadDir then IO.FS.createDir signoffDir
    -- writeNew never replaces a pre-existing approval, even in a concurrent invocation.
    let approvalHandle ← IO.FS.Handle.mk approval .writeNew
    transaction.modify fun t => { t with wroteApproval := true }
    approvalHandle.putStr (approvalText o p sha)
    approvalHandle.flush
    let rowHandle ← IO.FS.Handle.mk row .writeNew
    transaction.modify fun t => { t with wroteRow := true }
    rowHandle.putStr (allowRow newLine)
    rowHandle.flush
    let out ← match ← bounded (postcheck inp p oldText beforeSha) with
      | .ok out => pure out
      | .error k => return refused (privateFindingKey name normalized k)
    transaction.modify fun t => { t with committed := true }
    let lineNumber := (lines.toList.takeWhile (· != ready)).length + 1
    let state := if out.findings.isEmpty then "green" else "not_excused"
    let summary := s!"SIGNOFF name_sha256 {String.ofList (sha.toList.take 12)}; RELEASE-NOTES.md line {lineNumber}; elsewhere: none; read set: clean; B-09: {state}"
    return { code := 0, key := "written", summary? := some summary }
  finally
    let t ← transaction.get
    if !t.committed then
      -- Free this transaction's evidence before allocating the restoration temp.
      -- Each cleanup is attempted even if another cleanup raises an IO error.
      try
        if t.wroteRow then IO.FS.removeFile row
      finally
        try
          if t.wroteApproval then IO.FS.removeFile approval
        finally
          try
            if !hadDir && (← entryExists signoffDir) then IO.FS.removeDir signoffDir
          finally
            if t.wroteNotes then atomicWrite (o.tree / "RELEASE-NOTES.md") oldBytes

private def safeWrite (o : Opts) (input : IO (Except String String)) (fixtureMode : Bool) : IO Result := do
  try writeImpl o input fixtureMode
  catch _ => return refused "io_refused"

/-- Production always requires all 48 units. The action is evaluated only after authority and line checks. -/
def signoffTree (o : Opts) (input : IO (Except String String)) : IO Result := safeWrite o input false

/-- For Lean tests only, like restampTreeFixture; never selected from a command argument. -/
def signoffTreeFixture (o : Opts) (input : IO (Except String String)) : IO Result := safeWrite o input true

def printResult (r : Result) : IO UInt32 := do
  if let some line := r.summary? then IO.println line
  IO.println (if r.code == 0 then "SIGNOFF written" else "SIGNOFF refused " ++ r.key)
  return r.code

def runSignoff (args : List String) : IO UInt32 := do
  try
    let o ← match parseArgs args with
      | .ok o => pure o
      | .error _ => return ← printResult (refused "usage" 2)
    -- Obtain the stream now, but read it only inside the deferred action after authorization.
    let stream ← IO.getStdin
    let result ← signoffTree o (readName stream)
    let code ← printResult result
    if result.key == "timeout" then
      -- A blocked stdin syscall cannot cooperatively cancel. Runtime shutdown
      -- otherwise waits for its dedicated thread after the deadline has passed.
      -- The transaction's rollback has completed before signoffTree returns.
      (← IO.getStdout).flush
      IO.Process.forceExit 1
    return code
  catch _ => printResult (refused "io_refused")

end V1.Signoff
