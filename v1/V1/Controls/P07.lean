import V1.Controls.P06

namespace V1.Controls.P07
open V1 V1.Chain P06.Packet

/-! ## Core -/

private def ep (s : String) := "evidence/process/p07/" ++ s
private def jobAnchor (s : String) := P06.Packet.identity s "P07"

structure Policy where
  launchers : Array String
  shared : Array String
  orphanMin : Nat
  minMatch : Nat
  deriving Inhabited

structure Job where
  id : String
  state : String
  ends : Array String
  due : Instant
  dueText : String
  next : String
  matchText : String
  folder : String
  closed : Option Instant
  deriving Inhabited

structure Process where
  pid : Nat
  ppid : Nat
  started : Option Instant
  command : String
  deriving Inhabited

structure Snapshot where
  jobs : Array Job
  ps : Array Process
  ends : Array (String × String × String)
  register : Array Base.Value
  runs : Array Base.Value
  capture : Base.Value
  capturedAt : Instant
  now : Instant
  nowText : String
  policy : Policy
  deriving Inhabited

private def optionalStr (a : String) (v : Base.Value) (k : String) : Except Finding String :=
  match valField? v k with
  | none | some .null => .ok ""
  | some (.str s) => .ok (Base.text s)
  | _ => .error (malformed a s!"{k} is not a string")

private def parsePolicy (txt : String) : Except Finding Policy := do
  let a := "policy/PROCESS.toml"
  let v ← toml a txt
  let some p := valField? v "p07" | throw (malformed a "no [p07]")
  let launchers ← strings a p "launchers"
  let shared ← strings a p "shared_names"
  let orphanMin ← nat a p "orphan_after_min"
  let minMatch ← nat a p "min_match_len"
  if minMatch == 0 then throw (malformed a "zero min_match_len")
  for k in #["launchers", "shared_names", "orphan_after_min", "min_match_len"] do
    let _ ← str a p (k ++ "_ruling")
  return { launchers, shared, orphanMin, minMatch }

private def parseJobs (txt : String) : Except Finding (Array Job) := do
  let a := ep "MASTER.jsonl"
  let rows ← jsonLines a txt
  let mut jobs : Array Job := #[]
  for r in rows do
    let id ← str a r "id"
    let state ← str a r "state"
    if state != "open" && state != "closed" then throw (malformed a "unknown job state")
    if jobs.any (fun j => j.id == id) then throw (malformed a "duplicate job id")
    let dueText ← str a r "expect_by"
    let due ← instant a dueText
    let ends ← strings a r "ends" true
    let next ← str a r "then"
    let matchText ← optionalStr a r "match"
    let folder ← optionalStr a r "folder"
    let closedText ← optionalStr a r "closed_at"
    if state == "closed" && closedText.isEmpty then throw (malformed a "closed job has no closed_at")
    let closed ← if closedText.isEmpty then pure none else some <$> instant a closedText
    jobs := jobs.push { id, state, ends, due, dueText, next, matchText, folder, closed }
  return jobs

private def splitWords (s : String) : Array String := Id.run do
  let mut words := #[]
  let mut word := ""
  for c in s.toList do
    if c.isWhitespace then
      if !word.isEmpty then words := words.push word
      word := ""
    else word := word.push c
  if !word.isEmpty then words := words.push word
  return words

/-- POSIX shlex's quotes/backslashes for argv selection; malformed quoting uses the predecessor's ps fallback. -/
private def parsedShellWords (s : String) : Option (Array String) := Id.run do
  let mut words := #[]
  let mut word := ""
  let mut active := false
  let mut quote : Option Char := none
  let mut escape := false
  for c in s.toList do
    if escape then word := word.push c; escape := false; active := true
    else if c == '\\' && quote != some '\'' then escape := true; active := true
    else if let some q := quote then
      if c == q then quote := none else word := word.push c
    else if c == '\'' || c == '"' then quote := some c; active := true
    else if c.isWhitespace then
      if active then words := words.push word
      word := ""; active := false
    else word := word.push c; active := true
  if quote.isSome || escape then return none
  if active then words := words.push word
  return some words

def shellWords (s : String) : Array String :=
  (parsedShellWords s).getD (splitWords s)

private def basename (s : String) := (System.FilePath.mk s).fileName.getD s
private def pythonProgram (s : String) : Bool :=
  s == "python" || (s.startsWith "python" &&
    ((String.ofList (s.toList.drop 6)).splitOn ".").all (fun part => !part.isEmpty && part.toList.all Char.isDigit))

/-- Port of executed_script: incidental launcher names in arguments are never launchers. -/
def executedScript (command : String) : Option String := Id.run do
  let mut w := shellWords command
  if w.isEmpty then return none
  if basename w[0]! == "env" then
    w := w.extract 1 w.size
    while !w.isEmpty do
      let a := w[0]!
      if a == "--" then w := w.extract 1 w.size; break
      if a == "-u" || a == "--unset" then w := w.extract 2 w.size
      else if a == "-i" || a == "--ignore-environment" || a.contains '=' then w := w.extract 1 w.size
      else if a.startsWith "-" then return none
      else break
    if w.isEmpty then return none
  let program := basename w[0]!
  let shell := #["sh", "bash", "dash", "zsh", "ksh"].contains program
  if !shell && !pythonProgram program then return some w[0]!
  let mut args := w.extract 1 w.size
  while !args.isEmpty do
    let a := args[0]!
    args := args.extract 1 args.size
    if a == "--" then return args[0]?
    if a == "-" then return none
    if !a.startsWith "-" && !a.startsWith "+" then return some a
    if shell then
      if #["-o", "+o", "-O", "+O", "--rcfile", "--init-file"].contains a then
        if args.isEmpty then return none
        args := args.extract 1 args.size
      else if #["--noprofile", "--norc", "--posix", "--restricted", "--login", "--verbose", "--debugger"].contains a then pure ()
      else if a.length < 2 || !(a.toList.drop 1).all (fun c => "abefhkmnptuvxBCEHPTilsrD".contains c) || a.contains 's' then return none
    else
      if #["-W", "-X", "--check-hash-based-pycs"].contains a then
        if args.isEmpty then return none
        args := args.extract 1 args.size
      else if a.startsWith "-c" || a.startsWith "-m" then return none
      else if !a.startsWith "-W" && !a.startsWith "-X" &&
          !(a.startsWith "-" && a.length > 1 && (a.toList.drop 1).all (fun c => "bBdEhiIOPqRsSuvVx".contains c)) then return none
  return none

private def ownProcess (command : String) : Bool := Id.run do
  let some parsed := parsedShellWords command | return false
  let mut w := parsed
  let assignment := fun (s : String) =>
    let name := (s.splitOn "=").headD ""
    s.contains '=' && (name.toList.head?).any (fun c => c.isAlpha || c == '_') && name.toList.all (fun c => c.isAlphanum || c == '_')
  while !w.isEmpty && assignment w[0]! do w := w.extract 1 w.size
  if w.isEmpty then return false
  let prog := basename w[0]!
  if #["control_watch.py", "heartbeat.py"].contains prog then return true
  if pythonProgram prog then
    for a in w.extract 1 w.size do
      if !a.startsWith "-" then return #["control_watch.py", "heartbeat.py"].contains (basename a)
  return false

private def psTime (captured : String) (s : String) : Except Finding Instant := do
  if let some t := parseRfc3339 s then return t
  -- BSD ps lstart: weekday month day hh:mm:ss year, local to capture's numeric offset.
  let ws := splitWords s
  if ws.size != 5 then throw (malformed (ep "PS.tsv") "invalid process start")
  let months := #["Jan", "Feb", "Mar", "Apr", "May", "Jun", "Jul", "Aug", "Sep", "Oct", "Nov", "Dec"]
  let some mi := months.findIdx? (· == ws[1]!) | throw (malformed (ep "PS.tsv") "invalid start month")
  let some day := ws[2]!.toNat? | throw (malformed (ep "PS.tsv") "invalid start day")
  let offset := if captured.endsWith "Z" then "Z" else String.ofList (captured.toList.drop (captured.length - 6))
  instant (ep "PS.tsv") s!"{ws[4]!}-{pad2 (mi+1)}-{pad2 day}T{ws[3]!}{offset}"

private def parsePs (txt capture : String) : Except Finding (Array Process) := do
  let a := ep "PS.tsv"
  let lines := (txt.splitOn "\n").filter (!·.isEmpty)
  let tsv := lines.headD "" == "pid\tppid\tstarted\tcommand"
  let mut ps : Array Process := #[]
  for l in (if tsv then lines.drop 1 else lines) do
    let fields := if tsv then l.splitOn "\t" |>.toArray else splitWords (trimStr l)
    if (tsv && fields.size != 4) || (!tsv && fields.size < 8) then throw (malformed a "bad process row")
    let some pid := fields[0]!.toNat? | throw (malformed a "bad pid")
    let some ppid := fields[1]!.toNat? | throw (malformed a "bad ppid")
    if pid == 0 || ps.any (·.pid == pid) then throw (malformed a "zero or duplicate pid")
    let startText := if tsv then fields[2]! else String.intercalate " " (fields.extract 2 7).toList
    let started ← if startText == "unknown" then pure none else some <$> psTime capture startText
    let command := if tsv then fields[3]! else Id.run do
      -- Skip exactly seven fields in the original line, preserving command whitespace for its hash and parity.
      let mut chars := (trimStr l).toList
      for _ in [:7] do
        chars := chars.dropWhile (!·.isWhitespace)
        chars := chars.dropWhile Char.isWhitespace
      return String.ofList chars
    if command.isEmpty then throw (malformed a "empty command")
    ps := ps.push { pid, ppid, started, command }
  if ps.isEmpty then throw (inputEmpty a "empty process inventory")
  return ps

private def parseEnds (txt : String) : Except Finding (Array (String × String × String)) := do
  let a := ep "ENDS.tsv"
  let ls := if txt.endsWith "\n" then txt.splitOn "\n" |>.dropLast else txt.splitOn "\n"
  if ls.headD "" != "job\tend\tstate" then throw (malformed a "ENDS header must be job/end/state")
  let mut out := #[]
  for l in ls.drop 1 do
    let fs := l.splitOn "\t" |>.toArray
    if fs.size != 3 || fs.any String.isEmpty || !#["exists", "absent", "unjudged"].contains fs[2]! then
      throw (malformed a "invalid ENDS row")
    if out.any (fun r => r.1 == fs[0]! && r.2.1 == fs[1]!) then throw (malformed a "duplicate end observation")
    out := out.push (fs[0]!, fs[1]!, fs[2]!)
  -- Header alone is legitimate exactly when no job has a file end; coverage checked after parsing jobs.
  return out

private def load (inp : CoreIn) : ExceptT Finding IO Snapshot := do
  let policy ← lift (parsePolicy (← ExceptT.mk (readPolicy inp "PROCESS.toml")))
  let jobs ← lift (parseJobs (← ExceptT.mk (readEvidence inp "process/p07/MASTER.jsonl")))
  let capture ← lift (toml (ep "CAPTURE.toml") (← ExceptT.mk (readEvidence inp "process/p07/CAPTURE.toml")))
  let capturedText ← lift (str (ep "CAPTURE.toml") capture "captured_at")
  let capturedAt ← lift (instant (ep "CAPTURE.toml") capturedText)
  let now ← lift (evalAt inp)
  let nowText := inp.at?.getD ""
  let ps ← lift (parsePs (← ExceptT.mk (readEvidence inp "process/p07/PS.tsv")) capturedText)
  let ends ← lift (parseEnds (← ExceptT.mk (readEvidence inp "process/p07/ENDS.tsv")))
  let register ← lift (jsonLines (ep "REGISTER.jsonl") (← ExceptT.mk (readEvidence inp "process/p07/REGISTER.jsonl")))
  if valFieldStr? (register[0]?.getD .null) "register" != some "stoicheia.control-register/1" || register.size < 2 then
    throw (malformed (ep "REGISTER.jsonl") "missing register metadata/rows")
  let register := register.extract 1 register.size
  let mut ids : Array String := #[]
  for row in register do
    let id ← lift (str (ep "REGISTER.jsonl") row "id")
    if ids.contains id then throw (malformed (ep "REGISTER.jsonl") "duplicate register id")
    ids := ids.push id
    let family ← lift (str (ep "REGISTER.jsonl") row "family")
    if !#["ctl", "crit", "build", "whys", "hook", "slow", "gate", "card", "review", "live", "defer"].contains family then
      throw (malformed (ep "REGISTER.jsonl") "unknown control family")
    let _ ← lift (instant (ep "REGISTER.jsonl") (← lift (str (ep "REGISTER.jsonl") row "first_seen")))
    let _ ← lift (nat (ep "REGISTER.jsonl") row "cadence_min")
    let _ ← lift (strings (ep "REGISTER.jsonl") row "code" true)
  let runs ← lift (jsonLines (ep "runs.jsonl") (← ExceptT.mk (readEvidence inp "process/p07/runs.jsonl")))
  for run in runs do
    let _ ← lift (str (ep "runs.jsonl") run "id")
    let rt ← lift (instant (ep "runs.jsonl") (← lift (str (ep "runs.jsonl") run "ran_at")))
    if !rt.le capturedAt then throw (malformed (ep "runs.jsonl") "run after capture")
    let verdict ← lift (str (ep "runs.jsonl") run "verdict")
    if !#["ok", "fail", "crash"].contains verdict then throw (malformed (ep "runs.jsonl") "invalid verdict")
  for (jid, e, _) in ends do
    if !jobs.any (fun j => j.state == "open" && j.id == jid && j.ends.contains e && !e.startsWith "watch:" && !e.startsWith "ran:" && !e.startsWith "pid-gone:") then
      throw (malformed (ep "ENDS.tsv") "observation names no open file end")
  return { jobs, ps, ends, register, runs, capture, capturedAt, now, nowText, policy }

private def words (p : Policy) (j : Job) (isOpen : Bool) : Array String :=
  let matchWords := (j.matchText.splitOn "|").map trimStr |>.filter (fun v => v.length >= p.minMatch && (isOpen || !p.shared.contains v))
  matchWords.toArray ++ (if (trimStr j.folder).length >= p.minMatch then #[trimStr j.folder] else #[])

private def underOpen (s : Snapshot) (p : Process) : Bool := Id.run do
  let openWords := s.jobs.filter (·.state == "open") |>.flatMap (words s.policy · true)
  let mut current := some p
  let mut seen : Array Nat := #[]
  while let some p := current do
    if seen.contains p.pid then return false
    seen := seen.push p.pid
    if openWords.any (containsSub p.command) then return true
    current := s.ps.find? (·.pid == p.ppid)
  return false

private def before (a b : Instant) := a.le b && !b.le a
private def addMinutes (t : Instant) (n : Nat) : Instant := { t with secs := t.secs + (n*60 : Nat) }

/-- Closed jobs' matching processes not under an open job, whose start does not follow the close. A process whose
    start was captured as `unknown` cannot be shown to predate the close: it is a candidate, never yet an orphan. -/
private def orphanCandidates (s : Snapshot) : Array (Job × Process) := Id.run do
  let mut out := #[]
  for p in s.ps do
    if ownProcess p.command || underOpen s p then continue
    for j in s.jobs do
      if j.state != "closed" then continue
      let some c := j.closed | continue
      if !before (addMinutes c s.policy.orphanMin) s.now then continue
      if p.started.any (fun start => !before start c) then continue
      if (words s.policy j false).any (containsSub p.command) then out := out.push (j, p)
  return out

/-- Orphans: candidates with a captured start before the close (S5 wave 2, P07 hole 5). -/
private def orphanPairs (s : Snapshot) : Array (Job × Process) :=
  (orphanCandidates s).filter (·.2.started.isSome)

/-- Candidates whose start is unknown: the observation needed to judge them is missing (an input failure). -/
private def unknownStartPairs (s : Snapshot) : Array (Job × Process) :=
  (orphanCandidates s).filter (·.2.started.isNone)

/-- Case-sensitive glob with *, ?, bracket sets/ranges and ! negation (fnmatchcase, including slash). -/
private partial def globList (pat text : List Char) : StateM (Std.HashMap (List Char × List Char) Bool) Bool := do
  if let some result := (← get)[(pat, text)]? then return result
  let result ← match pat, text with
  | [], [] => pure true
  | '*' :: ps, ts => do
    if ← globList ps ts then pure true
    else match ts with | [] => pure false | _ :: rest => globList pat rest
  | '?' :: ps, _ :: ts => globList ps ts
  | '[' :: ps, c :: ts => do
    let originalPs := ps
    let neg := ps.head? == some '!'
    let ps := if neg then ps.drop 1 else ps
    let leading := ps.head? == some ']'
    let rem := if leading then ps.drop 1 else ps
    let cls := rem.takeWhile (· != ']')
    let rest := rem.drop cls.length
    if rest.isEmpty then
      if c == '[' then return ← globList originalPs ts else return false
    let items := (if leading then [']'] else []) ++ cls
    let rec has : List Char → Bool
      | a :: '-' :: b :: xs => (a <= c && c <= b) || has xs
      | a :: xs => a == c || has xs
      | [] => false
    if has items != neg then globList (rest.drop 1) ts else pure false
  | p :: ps, t :: ts => if p == t then globList ps ts else pure false
  | _, _ => pure false
  modify (·.insert (pat, text) result)
  return result
private def glob (pat text : String) := ((globList pat.toList text.toList).run {}).1

structure WatchState where
  id : String
  family : String
  colour : String
  reason : String
  due : Bool
  covered : Bool := false
  deriving Inhabited

private def watchAssert (command : String) : Option (String × Nat) := do
  let w := shellWords command
  let prog ← w[0]?
  let prog := basename prog
  if !(prog == "python3" || (prog.startsWith "python3." && prog.length > 8 && (prog.toList.drop 8).all Char.isDigit)) then none
  let w := (w.extract 1 w.size).filter (· != "-B")
  if w.size != 5 || w[0]! != "boot/controls/control_watch.py" || w[1]! != "--assert" || w[3]! != "--max-red" then none
  let n ← w[4]!.toNat?
  return (w[2]!, n)

/-- Digest algorithm of Digests.digest: path NUL file-hash NUL, in declared order.
    File hashes must be captured, never read from the judged workspace. -/
private def codeDigest (s : Snapshot) (code : Array String) : Except Finding String := do
  if code.isEmpty then return ""
  let some d := valField? s.capture "code_sha256" | throw (malformed (ep "CAPTURE.toml") "watch end needs [code_sha256]")
  let mut bytes := ""
  for path in code do
    let hash ← str (ep "CAPTURE.toml") d path
    if hash != "<missing>" && (hash.length != 64 || !hash.toList.all (fun c => c.isDigit || ('a' <= c && c <= 'f'))) then
      throw (malformed (ep "CAPTURE.toml") "invalid captured code digest")
    bytes := bytes ++ path ++ String.singleton (Char.ofNat 0) ++ hash ++ String.singleton (Char.ofNat 0)
  return sha bytes

/-- Run-based states and the self-asserting deferrals, evaluated from captured records.
    Sources absent from the specified packet (live hook clocks, review TSV, runner text, slow stamps)
    are unjudged, never fabricated GREEN. See NOTES.md's packet contract gap. -/
private def watchStates (s : Snapshot) (requested : String) : Except Finding (Array WatchState) := do
  let a := ep "REGISTER.jsonl"
  -- Only states read by this end (and the current assertions covering them) are needed.
  -- An unrelated live hook cannot make a ctl:* end unjudged.
  let mut needed := s.register.filter (fun r => requested == "due=0" || glob requested ((valFieldStr? r "id").getD "")) |>.map (fun r => (valFieldStr? r "id").getD "")
  for _ in [:s.register.size] do
    for row in s.register do
      if valFieldStr? row "family" != some "defer" then continue
      let id ← str a row "id"
      let some terms := valField? row "terms" | throw (malformed a "deferral has no terms")
      let pattern ← optionalStr a terms "control"
      if !needed.contains id && !needed.any (glob pattern) then continue
      if !needed.contains id then needed := needed.push id
      if let some (pat, _) := watchAssert ((valFieldStr? row "command").getD "") then
        for other in s.register do
          let oid := (valFieldStr? other "id").getD ""
          if valFieldStr? other "family" != some "defer" && glob pat oid && !needed.contains oid then needed := needed.push oid
  let mut states : Array WatchState := #[]
  for row in s.register do
    let id ← str a row "id"
    if !needed.contains id then continue
    let family ← str a row "family"
    if family == "defer" then continue
    let command ← optionalStr a row "command"
    let code ← strings a row "code" true
    let cadence ← nat a row "cadence_min"
    let mut runs : Array (Instant × Base.Value) := #[]
    for r in s.runs do
      if valFieldStr? r "id" == some id && valFieldStr? r "runner" == some "boot/controls/control_watch.py" then
        runs := runs.push (← instant (ep "runs.jsonl") (← str (ep "runs.jsonl") r "ran_at"), r)
    runs := runs.qsort (fun x y => before x.1 y.1)
    let mut colour := "RED"
    let mut reason := "never-run"
    let mut isDue := false
    if family == "live" && id == "live:orphans" then
      if !(unknownStartPairs s).isEmpty then
        throw (failure "end_unjudged" [jobAnchor id, hashAnchor "watch-state"] s!"orphan watch needs captured process start times: {id}")
      colour := if (orphanPairs s).isEmpty then "GREEN" else "RED"
      reason := if colour == "GREEN" then "" else "orphan"
    else if #["live", "review", "whys", "slow", "gate"].contains family then
      -- These states consume additional observations the fixed packet does not provide.
      throw (failure "end_unjudged" [jobAnchor id, hashAnchor "watch-state"] s!"watch state needs uncaptured {family} observations: {id}")
    else if family == "build" then reason := "build-stands"
    else if runs.isEmpty then
      reason := if family == "ctl" && command.isEmpty then "not-built" else if family == "card" && command.isEmpty then "no-delivery-script" else "never-run"
    else
      let (ran, last) := runs[runs.size-1]!
      let verdict ← str (ep "runs.jsonl") last "verdict"
      let error ← optionalStr (ep "runs.jsonl") last "error"
      let recorded ← optionalStr (ep "runs.jsonl") last "digest"
      let changed := !code.isEmpty && (← codeDigest s code) != recorded
      if verdict == "crash" then
        colour := "BROKEN"; reason := "crash"
        isDue := error.startsWith "launch failed" || error.startsWith "timed out" || changed || before (addMinutes ran cadence) s.now
      else if (family == "ctl" || family == "card") && command.isEmpty then
        reason := if family == "ctl" then "not-built" else "no-delivery-script"
      else if changed then reason := "stale-code"
      else if before (addMinutes ran cadence) s.now then reason := "stale-age"
      else if verdict == "fail" then reason := if error.isEmpty then "red" else "not-run"
      else colour := "GREEN"; reason := ""
    if command.isEmpty then isDue := false
    else if colour != "BROKEN" then isDue := #["never-run", "stale-age", "stale-code"].contains reason
    states := states.push { id, family, colour, reason, due := isDue }
  -- Deferrals' watch_assert counts current states (never accepts a stored green assertion). S5 wave 2, P07 hole 1:
  -- every deferral is judged on the same non-deferral states (`baseStates`), never on deferrals pushed before it, so
  -- the verdict does not depend on REGISTER.jsonl's row order.
  let baseStates := states
  let mut covering : Array String := #[]
  for row in s.register do
    if valFieldStr? row "family" != some "defer" then continue
    let id ← str a row "id"
    if !needed.contains id then continue
    let command ← optionalStr a row "command"
    let some terms := valField? row "terms" | throw (malformed a "deferral has no terms")
    let owner ← optionalStr a terms "owner"
    let expiry ← optionalStr a terms "expiry"
    let pattern ← optionalStr a terms "control"
    let disposition ← optionalStr a terms "disposition"
    let expiryOK := (parseRfc3339 expiry).any (before s.now)
    let mut green := !owner.isEmpty && owner != "-" && expiryOK &&
      s.register.any (fun r => let fam := (valFieldStr? r "family").getD ""; fam != "live" && fam != "defer" && glob pattern ((valFieldStr? r "id").getD "")) &&
      !command.isEmpty && #["tag", "after-tag"].contains disposition
    if let some (pat, limit) := watchAssert command then
      green := green && (baseStates.filter (fun st => glob pat st.id && st.colour != "GREEN")).size <= limit
    else
      -- A non-self-assert interim check uses its own fresh run, with the same digest/age rules.
      let code ← strings a row "code" true
      let cadence ← nat a row "cadence_min"
      let runs := (s.runs.filter (fun r => valFieldStr? r "id" == some id && valFieldStr? r "runner" == some "boot/controls/control_watch.py")).qsort
        (fun x y => before ((parseRfc3339 ((valFieldStr? x "ran_at").getD "")).getD default) ((parseRfc3339 ((valFieldStr? y "ran_at").getD "")).getD default))
      let last := runs[runs.size-1]?.getD .null
      let ran := (parseRfc3339 ((valFieldStr? last "ran_at").getD "")).getD default
      green := green && !runs.isEmpty && valFieldStr? last "verdict" == some "ok" &&
        s.now.le (addMinutes ran cadence) && (code.isEmpty || valFieldStr? last "digest" == some (← codeDigest s code))
    if green then covering := covering.push pattern
    states := states.push { id, family := "defer", colour := if green then "GREEN" else "RED", reason := if green then "" else "interim-red", due := false }
  return states.map fun st => { st with covered := st.colour == "RED" && st.family != "live" && st.family != "defer" && covering.any (glob · st.id) }

private def endMet (s : Snapshot) (j : Job) (e : String) : Except Finding Bool := do
  if e.startsWith "pid-gone:" then
    let some pid := (String.ofList (e.toList.drop 9)).toNat? | throw (malformed (ep "MASTER.jsonl") "invalid pid-gone end")
    if pid == 0 then throw (malformed (ep "MASTER.jsonl") "zero pid-gone end")
    return !s.ps.any (·.pid == pid)
  if e.startsWith "watch:" || e.startsWith "ran:" then
    let isWatch := e.startsWith "watch:"
    let pattern := String.ofList (e.toList.drop (if isWatch then 6 else 4))
    let states ← (watchStates s pattern).mapError (fun f => if f.key.startsWith "end_unjudged:" then
      failure "end_unjudged" [jobAnchor j.id, hashAnchor e] f.msg else f)
    if isWatch && pattern == "due=0" then return !states.any (·.due)
    let selected := states.filter (glob pattern ·.id)
    if selected.isEmpty then throw (failure "end_unjudged" [jobAnchor j.id, hashAnchor e] s!"end matches no captured control: {e}")
    return selected.all (fun st => if isWatch then st.colour == "GREEN" || st.covered else
      st.colour != "BROKEN" && !#["never-run", "stale-age", "stale-code"].contains st.reason)
  if e.contains ':' && !(containsSub e "::") then
    throw (failure "end_unjudged" [jobAnchor j.id, hashAnchor e] s!"end kind not judged: {e}")
  let path := (e.splitOn "::").headD ""
  if !safeRel path || path.startsWith "boot/lines/" then
    throw (failure "end_unjudged" [jobAnchor j.id, hashAnchor e] "unsafe file end")
  let some (_, _, value) := s.ends.find? (fun (jid, endText, _) => jid == j.id && endText == e) |
    throw (inputMissing (ep "ENDS.tsv") s!"missing observation for {j.id}'s file end")
  if value == "unjudged" then throw (failure "end_unjudged" [jobAnchor j.id, hashAnchor e] "capture could not judge file end")
  return value == "exists"

private def minuteDifference (later earlier : Instant) : Nat :=
  let secs := later.secs - earlier.secs
  let secs := if later.nanos * 10 ^ earlier.fractionDigits < earlier.nanos * 10 ^ later.fractionDigits then secs - 1 else secs
  (secs / 60).toNat
private def hm (s : String) := String.ofList (s.toList.drop 11 |>.take 5)
private def stamp (s : String) : String := Id.run do
  let month := (String.ofList (s.toList.drop 5 |>.take 2)).toNat?.getD 0
  let months := #["Jan", "Feb", "Mar", "Apr", "May", "Jun", "Jul", "Aug", "Sep", "Oct", "Nov", "Dec"]
  return (String.ofList (s.toList.drop 8 |>.take 2)) ++ " " ++ months.getD (month-1) "???" ++ " " ++ hm s

private def evaluate (s : Snapshot) : CoreOut := Id.run do
  if !s.capturedAt.le s.now then
    return .ofFindings #[failure "capture_time_mismatch" [ep "CAPTURE.toml"] "evaluation predates capture"]
  let mut fs := #[]
  for j in s.jobs.filter (·.state == "open") do
    let mut done := true
    let mut missing : Array String := #[]
    let mut invalid := false
    for e in j.ends do
      match endMet s j e with
      | .error f => fs := fs.push f; invalid := true
      | .ok met => if !met then done := false; missing := missing.push e
    if invalid then continue
    if done then fs := fs.push (failure "due" [jobAnchor j.id] s!"DUE      {j.id}: ended; next: {j.next}")
    else if before j.due s.now then
      fs := fs.push (failure "overdue" [jobAnchor j.id] s!"OVERDUE  {j.id}: {minuteDifference s.now j.due} min past {hm j.dueText}; missing: {String.intercalate ", " missing.toList}")
  -- S5 wave 2, P07 holes 2-4: a job's `match` alternatives are trimmed (a blank alternative matches nothing), they
  -- are searched in the command alone (never in the pid, so `102` does not claim process 102), and no launcher path
  -- is exempt (P07 declares no exemption for `.dlp-regression-` folders; the r41 advisory read found none in its
  -- registry row or spec).
  let openMatches := s.jobs.filter (·.state == "open") |>.flatMap (fun j => ((j.matchText.splitOn "|").map trimStr |>.filter (!·.isEmpty)).toArray)
  for p in s.ps do
    let script := executedScript p.command
    if script.any (fun f => s.policy.launchers.contains (basename f)) &&
        !openMatches.any (fun m => containsSub p.command m) then
      fs := fs.push (failure "unregistered" [hashAnchor p.command] s!"UNREGISTERED  {String.ofList (s!"{p.pid} {p.command}".toList.take 200)}")
  for (j, p) in orphanPairs s do
    fs := fs.push (failure "orphan" [jobAnchor j.id, hashAnchor p.command] s!"ORPHAN   {j.id}: pid {p.pid}: {p.command}")
  if let some (j, p) := (unknownStartPairs s)[0]? then
    fs := fs.push (inputMalformed (ep "PS.tsv") s!"process {p.pid} matches closed job {j.id} but its start is unknown")
  return .ofFindings fs

def core (inp : CoreIn) : IO CoreOut := do
  if inp.evidence?.isNone then return .ofFindings #[inputMissing "--evidence" "no evidence packet supplied"]
  match ← (load inp).run with
  | .error f => return .ofFindings #[f]
  | .ok s => return evaluate s

def legacySummary (inp : CoreIn) (out : CoreOut) : IO String := do
  match ← (load inp).run with
  | .error _ => return s!"heartbeat: input unavailable, 0 open, {out.findings.size} to act on"
  | .ok s => return s!"heartbeat: {stamp s.nowText}, {(s.jobs.filter (·.state == "open")).size} open, {out.findings.size} to act on"

/-- Test-only informational formatter: the CLI prints failures plus the registered one-line summary. -/
def legacyLines (inp : CoreIn) (out : CoreOut) : IO (Array String) := do
  let mut lines := out.findings.map (·.msg)
  if let .ok s ← (load inp).run then
    for j in s.jobs.filter (·.state == "open") do
      if !(out.findings.any (fun f => #[mkKey "due" [jobAnchor j.id], mkKey "overdue" [jobAnchor j.id]].contains f.key)) then
        lines := lines.push s!"RUNNING  {j.id}: expected by {hm j.dueText} ({minuteDifference j.due s.now} min)"
    if !(s.jobs.any (·.state == "open")) then lines := lines.push "heartbeat: no open job"
  return lines.push (← legacySummary inp out)

private def plant (fixture key : String) : PlantDecl :=
  { check := "heartbeat", fixture := "testdata/chain/P07/" ++ fixture, target := "process-ok", key }

def control : Control := {
  id := "P07", family := "process", scope := "global"
  control := "Every heartbeat job has an end, every launcher is registered, no orphan"
  redWhen := "due, overdue, unregistered, orphan or unjudged end"
  upstream := "captured schedule, processes, end observations and control-watch records"
  release := "all"
  note := "Snapshot observations; deadlines and orphan grace evaluated at --at"
  edges := #[{
    id := "heartbeat", fromPats := #["process", "policy", "evaluation"], toPat := "process-ok",
    check := "heartbeat", status := .built, order := 1610 }]
  routes := #[{
    check := "heartbeat", clean := "testdata/chain/P07/clean", plant := "testdata/chain/P07/plant-overdue",
    target := "process-ok", key := "overdue:J901" }]
  plants := #[
    plant "plant-own-id" ("overdue:" ++ hashAnchor "P07"),
    plant "plant-decimal-hash" ("unregistered:" ++ hashAnchor "/bin/bash boot/scripts/codex_job.sh unowned-Zedd-511"),
    plant "plant-due" "due:J901",
    plant "plant-ran-red-due" "due:J901",
    plant "plant-watch-assert-covered" "due:J901",
    plant "plant-pid-due" "due:J901",
    plant "plant-evidence-missing" "input_missing:--evidence",
    plant "plant-policy-missing" "input_missing:--policy",
    plant "plant-unregistered" ("unregistered:" ++ hashAnchor "/bin/bash boot/scripts/codex_job.sh unowned-Quillfeather"),
    plant "plant-orphan" ("orphan:J902:" ++ hashAnchor "worker boot/jobs/Zack-fixture"),
    plant "plant-capture-time" "capture_time_mismatch:evidence/process/p07/CAPTURE.toml",
    plant "plant-end-unjudged" ("end_unjudged:J901:" ++ hashAnchor "unknown:end"),
    plant "plant-end-missing" "input_missing:evidence/process/p07/ENDS.tsv",
    plant "plant-watch-due" "due:J901",
    plant "plant-ran-due" "due:J901",
    plant "plant-at-missing" "input_missing:--at",
    plant "plant-reordered" "overdue:J901",
    plant "plant-missing-MASTER-jsonl" "input_missing:evidence/process/p07/MASTER.jsonl",
    plant "plant-missing-PS-tsv" "input_missing:evidence/process/p07/PS.tsv",
    plant "plant-missing-ENDS-tsv" "input_missing:evidence/process/p07/ENDS.tsv",
    plant "plant-missing-CAPTURE-toml" "input_missing:evidence/process/p07/CAPTURE.toml",
    plant "plant-missing-REGISTER-jsonl" "input_missing:evidence/process/p07/REGISTER.jsonl",
    plant "plant-missing-runs-jsonl" "input_missing:evidence/process/p07/runs.jsonl",
    plant "plant-missing-PROCESS-toml" "input_missing:policy/PROCESS.toml",
    plant "plant-empty-master" "input_empty:evidence/process/p07/MASTER.jsonl",
    plant "plant-malformed-time" "input_malformed:evidence/process/p07/MASTER.jsonl",
    plant "plant-unreadable-ps" "input_unreadable:evidence/process/p07/PS.tsv"
  ]
  inputs := #["--evidence:process/p07", "--policy:PROCESS.toml", "--at"]
  causes := #["due", "overdue", "unregistered", "orphan", "end_unjudged", "capture_time_mismatch"]
  cores := #[("heartbeat", .global core)]
  legacySummary? := some legacySummary
}
end V1.Controls.P07

/-! ## Adapter -/
-- globalAdapter is registered by the frozen fileCoreAdapter over control.cores.
