import V1.Controls.Core
import V1.Controls.Adapt

namespace V1.Controls.P06
open V1 V1.Chain

/-! ## Core -/

/- Packet helpers shared with P07; candidates for integration, not copies of frozen functions. -/
namespace Packet
def lift (x : Except Finding α) : ExceptT Finding IO α := ExceptT.mk (pure x)

def safeRel (s : String) : Bool :=
  !s.isEmpty && !(System.FilePath.mk s).isAbsolute && !s.contains '\\' &&
  !s.toList.any (fun c => c.toNat < 32 || c.toNat == 127) &&
  (s.splitOn "/").all (fun p => !p.isEmpty && p != "." && p != "..")

def identity (s : String) (ownId : String := "") : String :=
  if s != ownId && (anchorForm? s).isSome && !s.contains ':' then s else hashAnchor s

def readOutside (root : Option System.FilePath) (kind rel : String) : IO (Except Finding String) := do
  let anchor := kind ++ "/" ++ rel
  let some root := root | return .error (inputMissing ("--" ++ kind) s!"no --{kind} supplied")
  if !safeRel rel then return .error (inputMalformed anchor "noncanonical packet path")
  try
    let mut p := root
    for part in rel.splitOn "/" do
      if (← p.symlinkMetadata).type == .symlink then
        return .error (inputUnreadable anchor "symlink on input path")
      p := p / part
    let m ← p.symlinkMetadata
    if m.type != .file then return .error (inputUnreadable anchor "input is not a regular file")
    match ← readUtf8File p with
    | .error _ => return .error (inputUnreadable anchor s!"cannot read {anchor} as UTF-8")
    | .ok txt =>
      if txt.isEmpty then return .error (inputEmpty anchor s!"empty {anchor}")
      return .ok txt
  catch e =>
    if e matches .noFileOrDirectory .. then return .error (inputMissing anchor s!"missing {anchor}")
    return .error (inputUnreadable anchor s!"unreadable {anchor}")

def malformed (anchor detail : String) : Finding := inputMalformed anchor s!"{anchor}: {detail}"
def str (anchor : String) (v : Base.Value) (k : String) : Except Finding String :=
  match valFieldStr? v k with
  | some s => if s.isEmpty then .error (inputEmpty anchor s!"empty {k}") else .ok s
  | none => .error (malformed anchor s!"missing string {k}")
def strings (anchor : String) (v : Base.Value) (k : String) (emptyOK := false) (unique := true) : Except Finding (Array String) := do
  let some xs := valField? v k >>= valList? | throw (malformed anchor s!"missing list {k}")
  let mut out := #[]
  for x in xs do
    let some s := valStr? x | throw (malformed anchor s!"{k} must contain strings")
    if s.isEmpty || (unique && out.contains s) then throw (malformed anchor s!"empty or duplicate {k} value")
    out := out.push s
  if !emptyOK && out.isEmpty then throw (inputEmpty anchor s!"empty {k}")
  return out

def nat (anchor : String) (v : Base.Value) (k : String) : Except Finding Nat :=
  match valField? v k with
  | some (.int n) => if n >= 0 then .ok n.toNat else .error (malformed anchor s!"negative {k}")
  | _ => .error (malformed anchor s!"missing integer {k}")

def toml (anchor txt : String) : Except Finding Base.Value :=
  (parseTomlStr txt).mapError (fun _ => malformed anchor "invalid TOML")
private def jsonUniqueKeys (txt : String) : Bool := Id.run do
  let cs := txt.toList.toArray
  let mut frames : Array (Bool × Array String) := #[]
  let mut i := 0
  while i < cs.size do
    let c := cs[i]!
    if c == '{' then frames := frames.push (true, #[])
    else if c == '[' then frames := frames.push (false, #[])
    else if c == '}' || c == ']' then frames := frames.pop
    else if c == '"' then
      let start := i
      i := i + 1
      let mut escaped := false
      while i < cs.size do
        if !escaped && cs[i]! == '"' then break
        escaped := !escaped && cs[i]! == '\\'
        i := i + 1
      if i >= cs.size then return false
      let stop := i + 1
      let mut next := stop
      while next < cs.size && cs[next]!.isWhitespace do next := next + 1
      if next < cs.size && cs[next]! == ':' then
        let some (true, keys) := frames.back? | return false
        let token := String.ofList (cs.extract start stop).toList
        let .ok value := Lean.Json.parse token | return false
        let .ok key := value.getStr? | return false
        if keys.contains key then return false
        frames := frames.set! (frames.size - 1) (true, keys.push key)
    i := i + 1
  return true

def json (anchor txt : String) : Except Finding Base.Value := do
  let v ← (parseJsonStr txt).mapError (fun _ => malformed anchor "invalid JSON")
  if !jsonUniqueKeys txt then throw (malformed anchor "duplicate JSON object key")
  return v

def jsonLines (anchor txt : String) : Except Finding (Array Base.Value) := do
  let lines := if txt.endsWith "\n" then txt.splitOn "\n" |>.dropLast else txt.splitOn "\n"
  if lines.isEmpty then throw (inputEmpty anchor "empty JSONL")
  let mut out := #[]
  for line in lines do
    let v ← json anchor line
    if (valDict? v).isNone then throw (malformed anchor "JSONL row is not an object")
    out := out.push v
  return out

def instant (anchor s : String) : Except Finding Instant :=
  match parseRfc3339 s with
  | some t => .ok t
  | none => .error (malformed anchor "invalid time (RFC 3339 with offset required)")
def evalAt (inp : CoreIn) : Except Finding Instant := do
  let some s := inp.at? | throw (inputMissing "--at" "no evaluation time")
  instant "--at" s

def sha (s : String) : String := Base.Sha256.digest s.toUTF8

def failure (cause : String) (anchors : List String := []) (msg : String := "") : Finding :=
  { key := mkKey cause anchors, msg := if msg.isEmpty then cause else msg }

/-- Lexical comments and leading Python string expressions are excluded; filenames must be whole words.
    Used for wiring, never to execute the captured source. A shell comment is a `#` that begins a word outside
    quotes (at a line's start, after an unescaped blank or after `;|&()`), to the end of its line, inline ones
    included; a `#` inside quotes (spanning lines too), escaped, or inside a word (`$#`, `a#b`, or after an
    escaped space or mid-word line continuation) is code. -/
def codeText (txt : String) (python : Bool) : String := Id.run do
  if !python then
    -- Keep quote state across physical lines; a quoted or escaped # is code.
    let cs := txt.toList.toArray
    let mut out := ""
    let mut inSingle := false
    let mut inDouble := false
    let mut esc := false
    let mut comment := false
    let mut tokenStart := true
    for c in cs do
      if comment then
        if c == '\n' then
          comment := false; tokenStart := true; out := out.push c
      else if esc then
        out := out.push c; esc := false
        if c != '\n' then tokenStart := false
      else if inSingle then
        out := out.push c
        if c == '\'' then inSingle := false
      else if inDouble then
        out := out.push c
        if c == '\\' then esc := true
        else if c == '"' then inDouble := false
      else if c == '\\' then
        out := out.push c; esc := true
      else if c == '\'' then
        out := out.push c; inSingle := true; tokenStart := false
      else if c == '"' then
        out := out.push c; inDouble := true; tokenStart := false
      else if c == '#' && tokenStart then comment := true
      else
        out := out.push c
        tokenStart := c.isWhitespace || ";|&()".contains c
    return out
  let cs := txt.toList.toArray
  let isQuote := fun c => c == '\'' || c == '"'
  let isPrefix := fun c => "rRuUbBfF".contains c
  let mut out := ""
  let mut i := 0
  let mut quote : Option (Char × Bool) := none
  let mut triple : Option (Char × Bool) := none
  let mut escaped := false
  let mut comment := false
  let mut depth := 0
  let mut docLead := true
  let suiteHeads := #["def", "class", "if", "elif", "else", "for", "while", "try", "except", "finally", "with", "match", "case", "async"]
  let mut stmtHead := ""
  let mut headState : Nat := 0
  while i < cs.size do
    let c := cs[i]!
    let three := i + 2 < cs.size && cs[i+1]! == c && cs[i+2]! == c && isQuote c
    if comment then
      if c == '\n' then comment := false; out := out.push c
    else if let some (q, suppress) := triple then
      if escaped then
        escaped := false
        if !suppress then out := out.push c
      else if c == '\\' then
        escaped := true
        if !suppress then out := out.push c
      else if c == q && three then
        triple := none
        i := i + 2
        out := out ++ (if suppress then " " else String.ofList [q,q,q])
      else if !suppress then out := out.push c
    else if let some (q, suppress) := quote then
      if !suppress then out := out.push c
      if escaped then escaped := false
      else if c == '\\' then escaped := true
      else if c == q then quote := none
    else if c == '#' then
      comment := true
    else if isQuote c then
      if depth == 0 && headState == 0 then headState := 2
      if three then
        triple := some (c, docLead)
        i := i + 2
        out := out ++ (if docLead then " " else String.ofList [c,c,c])
      else
        quote := some (c, docLead)
        out := out.push (if docLead then ' ' else c)
    else
      let isStringPrefix := docLead && isPrefix c &&
        ((i+1 < cs.size && isQuote cs[i+1]!) ||
          (i+2 < cs.size && isPrefix cs[i+1]! && isQuote cs[i+2]!))
      out := out.push (if isStringPrefix then ' ' else c)
      if depth == 0 && !isStringPrefix then
        if headState == 0 then
          if c.isAlpha || c == '_' then stmtHead := stmtHead.push c; headState := 1
          else if !c.isWhitespace then headState := 2
        else if headState == 1 then
          if c.isAlphanum || c == '_' then stmtHead := stmtHead.push c
          else headState := 2
      if c == '(' then depth := depth + 1
      else if c == '[' || c == '{' then depth := depth + 1; docLead := false
      else if c == ')' || c == ']' || c == '}' then depth := depth - 1
      else if c == ';' && depth == 0 then
        docLead := true; stmtHead := ""; headState := 0
      else if c == ':' && depth == 0 && !(i + 1 < cs.size && cs[i+1]! == '=') then
        if suiteHeads.contains stmtHead then
          docLead := true; stmtHead := ""; headState := 0
        else docLead := false
      else if !c.isWhitespace && !isStringPrefix then docLead := false
    if c == '\n' && depth == 0 && quote.isNone && triple.isNone &&
        !(i > 0 && cs[i-1]! == '\\') then
      docLead := true; stmtHead := ""; headState := 0
    i := i + 1
  return out

def wordIn (txt word : String) : Bool :=
  (txt.splitOn word).length > 1 && Id.run do
    let cs := txt.toList.toArray
    let ns := word.toList.toArray
    let mut cursor := 0
    while cursor <= cs.size do
      let some pos := findSubFrom cs ns cursor | return false
      let isWord := fun c : Char => c.isAlphanum || c == '_' || c == '.' || c == '-'
      if (pos == 0 || !isWord cs[pos-1]!) &&
          (pos + ns.size == cs.size || !isWord cs[pos+ns.size]!) then return true
      cursor := pos + 1
    return false
end Packet

structure LeakPolicy where
  version : String
  defaultSha : String
  projectRules : Array String
  changes : Array (String × String × Nat × String)
  outbound : Array String
  retired : Array String
  requiredTests : Array String
  deriving Inhabited

private def policyAnchor := "policy/LEAK-POLICY.toml"
private def evidenceAnchor (rel : String) := "evidence/process/leak/" ++ rel
private def itemAnchor (s : String) := Packet.identity s "P06"

private def parsePolicy (txt : String) : Except Finding LeakPolicy := do
  let v ← Packet.toml policyAnchor txt
  let schema ← Packet.str policyAnchor v "schema"
  if schema != "stoicheia.leak-policy/1" then throw (Packet.malformed policyAnchor "wrong schema")
  let version ← Packet.str policyAnchor v "version"
  if !version.toList.all (fun c => c.isAlphanum || c == '.' || c == '-' || c == '_' || c == '+') then
    throw (Packet.malformed policyAnchor "version must be one version token")
  let defaultSha ← Packet.str policyAnchor v "default_sha256"
  if defaultSha.length != 64 || !defaultSha.toList.all (fun c => c.isDigit || ('a' <= c && c <= 'f')) then
    throw (Packet.malformed policyAnchor "default_sha256 must be SHA-256")
  let projectRules ← Packet.strings policyAnchor v "project_rules"
  let outbound ← Packet.strings policyAnchor v "outbound"
  let retired ← Packet.strings policyAnchor v "retired"
  let requiredTests ← Packet.strings policyAnchor v "required_tests"
  for k in #["version", "default_sha256", "project_rules", "outbound", "retired", "required_tests"] do
    let _ ← Packet.str policyAnchor v (k ++ "_ruling")
  for p in outbound do
    if !Packet.safeRel p || p.contains ':' || p.toList.any Char.isWhitespace ||
        p == "P06" || (anchorForm? p).isNone then
      throw (Packet.malformed policyAnchor "outbound path cannot form a canonical finding anchor")
  for p in retired do
    if !Packet.safeRel p || p.contains '/' then throw (Packet.malformed policyAnchor "retired entry is not a filename")
  let some rows := valField? v "change" >>= valList? | throw (Packet.malformed policyAnchor "no changes")
  if rows.isEmpty then throw (inputEmpty policyAnchor "no change rows")
  let mut changes := #[]
  let mut olds : Array String := #[]
  for row in rows do
    let old ← Packet.str policyAnchor row "old"
    let some new := valFieldStr? row "new" | throw (Packet.malformed policyAnchor "change.new must be a string")
    let count ← Packet.nat policyAnchor row "count"
    let ruling ← Packet.str policyAnchor row "ruling"
    if count == 0 || olds.contains old then throw (Packet.malformed policyAnchor "zero count or duplicate change")
    changes := changes.push (old, new, count, ruling)
    olds := olds.push old
  return { version, defaultSha, projectRules, changes, outbound, retired, requiredTests }

private def splitRules (txt : String) : Except Finding (String × String × String) := do
  let lines := txt.splitOn "\n"
  let begins := lines.filter (fun l => l.startsWith "# ---- BEGIN: gitleaks ")
  let ends := lines.filter (fun l => l.startsWith "# ---- END: gitleaks ")
  if begins.length != 1 || ends.length != 1 then
    throw (Packet.malformed (evidenceAnchor "DLP-GITLEAKS.toml") "one BEGIN/END default block required")
  let parts := txt.splitOn (begins.head! ++ "\n")
  if parts.length != 2 then throw (Packet.malformed (evidenceAnchor "DLP-GITLEAKS.toml") "bad BEGIN marker")
  let bodyParts := parts[1]!.splitOn (ends.head! ++ "\n")
  if bodyParts.length != 2 then throw (Packet.malformed (evidenceAnchor "DLP-GITLEAKS.toml") "bad END marker")
  return (parts[0]!, bodyParts[0]!, bodyParts[1]!)

private def driftId (expected actual : String) : String := Id.run do
  let mut id := "allowlist"
  let mut pendingRule := false
  let es := expected.splitOn "\n" |>.toArray
  let as := actual.splitOn "\n" |>.toArray
  for i in [:max es.size as.size] do
    let e := es.getD i ""
    let a := as.getD i ""
    let t := trimStr a
    if t == "[allowlist]" || t == "[[allowlists]]" then id := "allowlist"; pendingRule := false
    if t == "[[rules]]" then pendingRule := true
    if pendingRule && t.startsWith "id = " then
      let val := trimStr (String.ofList (t.toList.drop 5))
      match parseTomlStr ("id = " ++ val) with
      | .ok v => id := (valFieldStr? v "id").getD id; pendingRule := false
      | _ => pure ()
    if e != a then
      if pendingRule then
        -- A removed rule/id is anchored by the expected enclosing identity.
        let next := (es.extract i es.size).find? (fun l => (trimStr l).startsWith "id = ")
        if let some l := next then
          if let .ok v := parseTomlStr l then id := (valFieldStr? v "id").getD id
      return itemAnchor id
  return itemAnchor id

private def wrapperPinned (txt version : String) : Bool := Id.run do
  let code := Packet.codeText txt true
  let mut vp := false
  let mut rp := false
  let mut versions := 0
  let mut rulePins := 0
  for l in code.splitOn "\n" do
    let l := trimStr l
    if l.startsWith "VERSION" then
      match l.splitOn "=" with
      | [lhs, rhs] =>
        if trimStr lhs == "VERSION" then
          versions := versions + 1
          vp := trimStr rhs == "'" ++ version ++ "'" || trimStr rhs == "\"" ++ version ++ "\""
      | _ => pure ()
    if l.startsWith "RULES" then
      match l.splitOn "=" with
      | [lhs, rhs] =>
        if trimStr lhs == "RULES" then
          rulePins := rulePins + 1
          rp := #["BOOT / 'DLP-GITLEAKS.toml'", "BOOT / \"DLP-GITLEAKS.toml\""].contains (trimStr rhs)
      | _ => pure ()
  return vp && rp && versions == 1 && rulePins == 1

private def ledgerAnchor := evidenceAnchor "launcher-audit-debt.json"

/-- The installed launcher-audit ledger (`boot/scripts/launcher-audit-debt.json`, hash-only since merge10): the
    (path, sha256) pairs approved whole, file rows of role `reviewed` (launchers) or `harness` (no model). Naming
    `leak_scan.py` is not proof that it runs; under the installed audit only these approved bytes are. -/
private def approvedBytes (txt : String) : Except Finding (Array (String × String)) := do
  let v ← Packet.json ledgerAnchor txt
  if valFieldStr? v "format" != some "launcher-audit-reviewed-debt/1" then
    throw (Packet.malformed ledgerAnchor "wrong ledger format")
  let some rows := valField? v "entries" >>= valList? | throw (Packet.malformed ledgerAnchor "missing entries")
  if rows.isEmpty then throw (inputEmpty ledgerAnchor "empty ledger")
  let mut out := #[]
  for row in rows do
    let some path := valFieldStr? row "path" | throw (Packet.malformed ledgerAnchor "entry without path")
    let some digest := valFieldStr? row "sha256" | throw (Packet.malformed ledgerAnchor "entry without sha256")
    let some role := valFieldStr? row "role" | throw (Packet.malformed ledgerAnchor "entry without role")
    if (valFieldStr? row "scope").getD "file" == "file" && (role == "reviewed" || role == "harness") then
      if digest.length != 64 || !digest.toList.all (fun c => c.isDigit || ('a' <= c && c <= 'f')) then
        throw (Packet.malformed ledgerAnchor "invalid sha256")
      out := out.push (path, digest)
  return out

structure CorpusCase where
  name : String
  path : String
  text : String
  expected : String
  changeHashes : Array String
  deriving Inhabited

private def corpus (txt : String) : Except Finding (Array CorpusCase) := do
  let a := "policy/leak-corpus.jsonl"
  let rows ← Packet.jsonLines a txt
  let mut cases : Array CorpusCase := #[]
  for row in rows do
    let name ← Packet.str a row "case"
    let path ← Packet.str a row "path"
    let some partValues := valField? row "parts" >>= valList? | throw (Packet.malformed a "parts must be a string array")
    let mut parts : Array String := #[]
    for value in partValues do
      let some part := valStr? value | throw (Packet.malformed a "parts must contain strings")
      parts := parts.push part
    let expected ← Packet.str a row "expect"
    let changeHashes ← Packet.strings a row "covers_changes" true
    for h in changeHashes do
      if h.length != 64 || !h.toList.all (fun c => c.isDigit || ('a' <= c && c <= 'f')) then
        throw (Packet.malformed a "covers_changes must name full SHA-256s of change.old")
    if !Packet.safeRel path || cases.any (fun c => c.name == name || c.path == path) then
      throw (Packet.malformed a "duplicate case/path or unsafe corpus path")
    if expected != "pass" && !(expected.startsWith "find:" && expected.length > 5) then
      throw (Packet.malformed a "unknown corpus expectation")
    cases := cases.push { name, path, text := String.join parts.toList, expected, changeHashes }
  return cases

private def runEngine (inp : CoreIn) (command version rules : String) (cases : Array CorpusCase) : IO CoreOut := do
  let some root ← checkerInstallRoot? | return .ofFindings #[Packet.failure "engine_failed" [] "checker installation not found from executable"]
  let work := root / ".control-work/P06"
  -- The installed executable alone chooses this work root, never cwd or the judged tree.
  if ← inJudgedTree inp.tree root then return .ofFindings #[Packet.failure "engine_failed" [] "checker installation is inside judged tree"]
  if (← isSymlinkPath (root / ".control-work")) || (← isSymlinkPath work) then
    return .ofFindings #[Packet.failure "engine_failed" [] "work root is a symlink"]
  removePathRec work
  try
    IO.FS.createDirAll (work / "corpus")
    IO.FS.writeFile (work / "rules.toml") rules
    for c in cases do
      let p := work / "corpus" / c.path
      if let some parent := p.parent then IO.FS.createDirAll parent
      IO.FS.writeFile p c.text
    let some ed := inp.evidence? | return .ofFindings #[inputMissing "--evidence" "missing engine packet"]
    let ed ← IO.FS.realPath ed
    let mut exe := System.FilePath.mk command
    if exe.isAbsolute then
      if ← inJudgedTree inp.tree exe then
        return .ofFindings #[Packet.failure "engine_failed" [] "engine command lies inside judged tree"]
    else
      let mut cur := ed
      let parts := #["process", "leak"] ++ (command.splitOn "/").toArray
      for idx in [:parts.size] do
        cur := cur / parts[idx]!
        let m ← cur.symlinkMetadata
        if m.type == .symlink || (idx + 1 < parts.size && m.type != .dir) ||
            (idx + 1 == parts.size && m.type != .file) then
          return .ofFindings #[Packet.failure "engine_failed" [] "engine command is a symlink or non-regular file"]
      exe := cur
    let cmd := if command.endsWith ".sh" then "/bin/sh" else exe.toString
    let cmdArgs := if command.endsWith ".sh" then #[exe.toString] else #[]
    let limit ← resolveStepTimeoutMs "gitleaks" inp.timeoutMs? inp.stepTimeouts
    let ver ← runProcTimed cmd (cmdArgs ++ #["version"]) (some work) #[] (some limit)
    if ver.timedOut then return .ofTimeout "gitleaks" "gitleaks version timed out"
    if ver.exitCode != 0 then return .ofFindings #[Packet.failure "engine_failed" [] "gitleaks version failed"]
    let mut fs := #[]
    if trimStr ver.stdout != version then
      fs := fs.push (Packet.failure "version_installed" [] "installed engine version differs from policy")
    let report := work / "report.json"
    let run ← runProcTimed cmd (cmdArgs ++ #["dir", (work / "corpus").toString, "--config", (work / "rules.toml").toString,
      "--no-banner", "--report-format", "json", "--report-path", report.toString]) (some work) #[] (some limit)
    if run.timedOut then return (.ofFindings fs) ++ .ofTimeout "gitleaks" "gitleaks corpus timed out"
    if run.exitCode != 0 && run.exitCode != 1 then
      return .ofFindings (fs.push (Packet.failure "engine_failed" [] "gitleaks corpus failed"))
    let hits ← match ← readUtf8File report with
      | .error _ => return .ofFindings (fs.push (Packet.failure "engine_failed" [] "gitleaks report unreadable"))
      | .ok txt =>
        match Packet.json "report.json" txt with
        | .error _ => return .ofFindings (fs.push (Packet.failure "engine_failed" [] "invalid gitleaks JSON report"))
        | .ok v =>
          let some xs := valList? v | return .ofFindings (fs.push (Packet.failure "engine_failed" [] "gitleaks report is not an array"))
          let mut hs : Array (String × String) := #[]
          for x in xs do
            let some file := valFieldStr? x "File" | return .ofFindings #[Packet.failure "engine_failed" [] "report row has no File"]
            let some rule := valFieldStr? x "RuleID" | return .ofFindings #[Packet.failure "engine_failed" [] "report row has no RuleID"]
            let matchedCases := cases.filter (fun c => file == c.path || file == (work / "corpus" / c.path).toString || file == "corpus/" ++ c.path)
            if matchedCases.size != 1 || rule.isEmpty then return .ofFindings #[Packet.failure "engine_failed" [] "unbound gitleaks report row"]
            hs := hs.push (matchedCases[0]!.path, rule)
          pure hs
    if (run.exitCode == 0) != hits.isEmpty then return .ofFindings (fs.push (Packet.failure "engine_failed" [] "report and engine exit disagree"))
    for c in cases do
      if c.expected == "pass" then
        if hits.any (fun h => h.1 == c.path) then fs := fs.push (Packet.failure "corpus_false" [itemAnchor c.name] "must-pass corpus case reported")
      else if !hits.contains (c.path, String.ofList (c.expected.toList.drop 5)) then
        fs := fs.push (Packet.failure "corpus_miss" [itemAnchor c.name] "required corpus finding missing")
    return .ofFindings fs
  catch _ => return .ofFindings #[Packet.failure "engine_failed" [] "engine unavailable or work/report unreadable"]
  finally removePathRec work

private def judge (inp : CoreIn) : ExceptT Finding IO CoreOut := do
  let policy ← ExceptT.mk (readPolicy inp "LEAK-POLICY.toml")
  let p ← Packet.lift (parsePolicy policy)
  let auth ← ExceptT.mk inp.authority
  let defaultText ← ExceptT.mk (readPolicy inp ("leak-default-" ++ p.version ++ ".toml"))
  let cases ← Packet.lift (corpus (← ExceptT.mk (readPolicy inp "leak-corpus.jsonl")))
  let rules ← ExceptT.mk (readEvidence inp "process/leak/DLP-GITLEAKS.toml")
  let (preamble, actual, project) ← Packet.lift (splitRules rules)
  let wrapper ← ExceptT.mk (readEvidence inp "process/leak/leak_scan.py")
  let live ← ExceptT.mk (readEvidence inp "process/leak/live-scripts.txt")
  let engine ← Packet.lift (Packet.toml (evidenceAnchor "engine.toml") (← ExceptT.mk (readEvidence inp "process/leak/engine.toml")))
  let command ← Packet.lift (Packet.str (evidenceAnchor "engine.toml") engine "command")
  if !(System.FilePath.mk command).isAbsolute && !Packet.safeRel command then
    throw (Packet.malformed (evidenceAnchor "engine.toml") "unsafe engine command")
  let tests ← Packet.lift (Packet.json (evidenceAnchor "TESTS.json") (← ExceptT.mk (readEvidence inp "process/leak/TESTS.json")))
  let ran ← Packet.lift (Packet.str (evidenceAnchor "TESTS.json") tests "ran_at")
  let rt ← Packet.lift (Packet.instant (evidenceAnchor "TESTS.json") ran)
  let now ← Packet.lift (Packet.evalAt inp)
  if !rt.le now then throw (Packet.malformed (evidenceAnchor "TESTS.json") "tests are from the future")
  let capture ← Packet.lift (Packet.toml (evidenceAnchor "CAPTURE.toml")
    (← ExceptT.mk (readEvidence inp "process/leak/CAPTURE.toml")))
  let captured ← Packet.lift (Packet.instant (evidenceAnchor "CAPTURE.toml")
    (← Packet.lift (Packet.str (evidenceAnchor "CAPTURE.toml") capture "captured_at")))
  if !rt.le captured || !captured.le now then
    throw (Packet.malformed (evidenceAnchor "CAPTURE.toml") "test/capture/evaluation times are inconsistent")
  let some observed := valField? capture "source" >>= valList? |
    throw (Packet.malformed (evidenceAnchor "CAPTURE.toml") "missing source hash observations")
  if observed.isEmpty then throw (inputEmpty (evidenceAnchor "CAPTURE.toml") "empty source observations")
  let mut observedHashes : Array (String × String) := #[]
  for row in observed do
    let path ← Packet.lift (Packet.str (evidenceAnchor "CAPTURE.toml") row "path")
    let digest ← Packet.lift (Packet.str (evidenceAnchor "CAPTURE.toml") row "sha256")
    if !Packet.safeRel path || observedHashes.any (·.1 == path) || digest.length != 64 ||
        !digest.toList.all (fun c => c.isDigit || ('a' <= c && c <= 'f')) then
      throw (Packet.malformed (evidenceAnchor "CAPTURE.toml") "invalid/duplicate source hash observation")
    observedHashes := observedHashes.push (path, digest)
  let some sources := valField? tests "sources" >>= valDict? | throw (Packet.malformed (evidenceAnchor "TESTS.json") "missing source digests")
  let some results := valField? tests "results" >>= valDict? | throw (Packet.malformed (evidenceAnchor "TESTS.json") "missing test results")
  if results.isEmpty then throw (inputEmpty (evidenceAnchor "TESTS.json") "empty results")
  if sources.isEmpty then throw (inputEmpty (evidenceAnchor "TESTS.json") "empty source digests")
  for (path, value) in sources do
    let some digest := valStr? value | throw (Packet.malformed (evidenceAnchor "TESTS.json") "source digest is not a string")
    if !Packet.safeRel path || digest.length != 64 || !digest.toList.all (fun c => c.isDigit || ('a' <= c && c <= 'f')) then
      throw (Packet.malformed (evidenceAnchor "TESTS.json") "invalid source digest/path")
  for (_, value) in results do
    let some verdict := valStr? value | throw (Packet.malformed (evidenceAnchor "TESTS.json") "test verdict is not a string")
    if !#["pass", "fail", "error"].contains verdict then throw (Packet.malformed (evidenceAnchor "TESTS.json") "invalid test verdict")
  let mut fs : Array Finding := #[]
  if (auth.grants ("leak-version:" ++ p.version)).isEmpty || !wrapperPinned wrapper p.version then
    fs := fs.push (Packet.failure "version_pin" [] "wrapper version/rules pin or version authority differs")
  if Packet.sha defaultText != p.defaultSha then fs := fs.push (Packet.failure "default_mismatch")
  let mut expected := defaultText
  for (old, new, count, ruling) in p.changes do
    let granted := (auth.grants ("leak-change:" ++ String.ofList ((Packet.sha old).toList.take 16))).contains ruling
    if !granted then fs := fs.push (Packet.failure "change_ungranted" [hashAnchor old])
    let n := (defaultText.splitOn old).length - 1
    if n != count || (expected.splitOn old).length - 1 != count then
      fs := fs.push (Packet.failure "change_unapplicable" [hashAnchor old])
    else if granted then expected := expected.replace old new
  if actual != expected then fs := fs.push (Packet.failure "rules_drift" [driftId expected actual] "default rules differ (text suppressed)")
  if (preamble.splitOn "\n").any (fun l => let t := trimStr l; !t.isEmpty && !t.startsWith "#") then
    fs := fs.push (Packet.failure "rules_drift" ["allowlist"] "unruled content before BEGIN default block")
  let mut seenProjectHeader := false
  for l in project.splitOn "\n" do
    let t := trimStr l
    if !t.isEmpty && !t.startsWith "#" then
      if t.startsWith "[" then
        seenProjectHeader := true
      else if !seenProjectHeader then
        fs := fs.push (Packet.failure "rules_drift" ["rules"] "unruled bare key before [[rules]] after END default block")
        break
  let projectDoc ← Packet.lift (Packet.toml (evidenceAnchor "DLP-GITLEAKS.toml") project)
  if let some pairs := valDict? projectDoc then
    for (k, _) in pairs do
      if k != "rules" then
        fs := fs.push (Packet.failure "rules_drift" [itemAnchor k] "unruled top-level section after END default block")
  let projectRows ← match valField? projectDoc "rules" with
    | none => pure #[]
    | some value =>
      let some rows := valList? value | throw (Packet.malformed (evidenceAnchor "DLP-GITLEAKS.toml") "rules must be an array")
      pure rows
  let mut seenProjectIds : Array String := #[]
  for r in projectRows do
    if (valDict? r).isNone then
      throw (Packet.malformed (evidenceAnchor "DLP-GITLEAKS.toml") "project rule entry must be a table")
    match valField? r "id" with
    | none =>
      if projectRows.size > p.projectRules.size then
        fs := fs.push (Packet.failure "rules_drift" ["rules"] "unruled anonymous rule after END default block")
    | some idVal =>
      let some rid := valStr? idVal | throw (Packet.malformed (evidenceAnchor "DLP-GITLEAKS.toml") "project rule id must be a string")
      if !p.projectRules.contains rid || seenProjectIds.contains rid then
        fs := fs.push (Packet.failure "rules_drift" [itemAnchor rid] "unruled or duplicate rule after END default block")
      seenProjectIds := seenProjectIds.push rid
  for rule in p.projectRules do
    if !(projectRows.any (fun r => valFieldStr? r "id" == some rule)) then fs := fs.push (Packet.failure "rule_missing" [itemAnchor rule])
  -- Corpus is a fixed policy asset. All project rules plus at least one case per ruled change must be exercised.
  for rule in p.projectRules do
    if !cases.any (fun c => c.expected == "find:" ++ rule) then throw (Packet.malformed "policy/leak-corpus.jsonl" "project rule has no must-find case")
  for (old, _, _, _) in p.changes do
    if !cases.any (fun c => c.changeHashes.contains (Packet.sha old)) then
      throw (Packet.malformed "policy/leak-corpus.jsonl" "a ruled change has no corpus case")
  if !cases.any (·.expected == "pass") then
    throw (inputEmpty "policy/leak-corpus.jsonl" "corpus lacks a must-pass case")
  let approved ← Packet.lift (approvedBytes (← ExceptT.mk (readEvidence inp "process/leak/launcher-audit-debt.json")))
  if !approved.contains ("boot/scripts/leak_scan.py", Packet.sha wrapper) then
    fs := fs.push (Packet.failure "unreviewed" ["scripts/leak_scan.py"] "wrapper bytes are not an approved ledger row")
  for path in p.outbound do
    let txt ← ExceptT.mk (readEvidence inp ("process/leak/launchers/" ++ path))
    if !approved.contains ("boot/" ++ path, Packet.sha txt) then
      fs := fs.push (Packet.failure "unreviewed" [path] "launcher bytes are not an approved ledger row")
    let code := Packet.codeText txt (path.endsWith ".py")
    if !Packet.wordIn code "leak_scan.py" then fs := fs.push (Packet.failure "unwired" [path])
    for file in p.retired do
      if Packet.wordIn code file then fs := fs.push (Packet.failure "retired_call" [path, itemAnchor file])
  let liveNames := live.splitOn "\n" |>.filter (fun l => !l.isEmpty)
  if liveNames.isEmpty then throw (inputEmpty (evidenceAnchor "live-scripts.txt") "empty script inventory")
  for path in liveNames do
    if !Packet.safeRel path then throw (Packet.malformed (evidenceAnchor "live-scripts.txt") "noncanonical inventory path")
    for file in p.retired do
      if (System.FilePath.mk path).fileName == some file then fs := fs.push (Packet.failure "retired_present" [itemAnchor file])
  -- Fixed source coverage is structural, not an owner-set threshold. Never trust only the supplied digest rows.
  let boundSources := #["scripts/leak_scan.py", "DLP-GITLEAKS.toml", "realtest/ghx.py",
    "scripts/test_gitleaks_rules.py", "scripts/test_leak_scan.py", "realtest/test_ghx.py"]
  for path in boundSources do
    let digest ← if path == "scripts/leak_scan.py" || path == "DLP-GITLEAKS.toml" || path == "realtest/ghx.py" then do
        let rel := if path == "scripts/leak_scan.py" then "leak_scan.py" else if path == "DLP-GITLEAKS.toml" then path else "launchers/" ++ path
        pure (Packet.sha (← ExceptT.mk (readEvidence inp ("process/leak/" ++ rel))))
      else do
        let some (_, digest) := observedHashes.find? (·.1 == "boot/" ++ path) |
          throw (Packet.malformed (evidenceAnchor "CAPTURE.toml") s!"missing current test source hash: {path}")
        pure digest
    let recorded := (sources.find? (·.1 == path)).bind (valStr? ∘ Prod.snd)
    if recorded != some digest then fs := fs.push (Packet.failure "tests_stale" [path])
  for name in p.requiredTests do
    match (results.find? (·.1 == name)).bind (valStr? ∘ Prod.snd) with
    | none => fs := fs.push (Packet.failure "test_missing" [itemAnchor name])
    | some "pass" => pure ()
    | some s =>
      if s != "fail" && s != "error" then throw (Packet.malformed (evidenceAnchor "TESTS.json") "invalid test verdict")
      fs := fs.push (Packet.failure "test_failed" [itemAnchor name])
  return (.ofFindings fs) ++ (← runEngine inp command p.version rules cases)

def core (inp : CoreIn) : IO CoreOut := do
  if inp.evidence?.isNone then return .ofFindings #[inputMissing "--evidence" "no evidence packet supplied"]
  match ← (judge inp).run with
  | .ok out => return out
  | .error f => return .ofFindings #[f]

-- Metadata and exact fixture keys are completed with the fixture corpus below.
private def plant (fixture key : String) : PlantDecl :=
  { check := "leak_guard", fixture := "testdata/chain/P06/" ++ fixture, target := "process-ok", key }

def control : Control := {
  id := "P06", family := "process", scope := "global"
  control := "Nothing private leaves: pinned gitleaks, ruled rules, corpus and outbound wiring"
  redWhen := "engine, rules, corpus, outbound wiring or digest-bound tests differ"
  upstream := "process packet and leak policy", release := "all"
  note := "Packet-only file core; bounded gitleaks engine is the sole external step"
  edges := #[{
    id := "leak_guard", fromPats := #["process", "policy", "evaluation"], toPat := "process-ok",
    check := "leak_guard", status := .built, order := 1600 }]
  routes := #[{
    check := "leak_guard", clean := "testdata/chain/P06/clean", plant := "testdata/chain/P06/plant-retired",
    target := "process-ok", key := "retired_call:scripts/astra_launch.sh:dlp_check.py" }]
  plants := #[
    plant "plant-version-whitespace" "input_malformed:policy/LEAK-POLICY.toml",
    plant "plant-project-absent" "rule_missing:bearer-token",
    plant "plant-doc-raw" "unwired:realtest/ghx.py",
    plant "plant-doc-single" "unwired:realtest/ghx.py",
    plant "plant-doc-paren" "unwired:realtest/ghx.py",
    plant "plant-doc-assigned-triple" "retired_call:realtest/ghx.py:dlp_check.py",
    plant "plant-missing-CAPTURE-toml" "input_missing:evidence/process/leak/CAPTURE.toml",
    plant "plant-malformed-capture" "input_malformed:evidence/process/leak/CAPTURE.toml",
    plant "plant-test-source-stale" "tests_stale:scripts/test_leak_scan.py",
    plant "plant-own-id" ("corpus_miss:" ++ hashAnchor "P06"),
    plant "plant-decimal-hash" ("change_ungranted:" ++ hashAnchor "/bin/bash boot/scripts/codex_job.sh unowned-Zedd-511"),
    plant "plant-default-mismatch" "default_mismatch",
    plant "plant-change-ungranted" ("change_ungranted:" ++ hashAnchor "(?i)^true|false|null$"),
    plant "plant-change-unapplicable" ("change_unapplicable:" ++ hashAnchor "(?i)^true|false|null$"),
    plant "plant-rule-missing" "rule_missing:lean-string-secret",
    plant "plant-version-pin" "version_pin",
    plant "plant-engine-failed" "engine_failed",
    plant "plant-empty-outbound" "input_empty:policy/LEAK-POLICY.toml",
    plant "plant-empty-required-tests" "input_empty:policy/LEAK-POLICY.toml",
    plant "plant-empty-results" "input_empty:evidence/process/leak/TESTS.json",
    plant "plant-evidence-missing" "input_missing:--evidence",
    plant "plant-policy-missing" "input_missing:--policy",
    plant "plant-stopword" "rules_drift:generic-api-key",
    plant "plant-paths" "rules_drift:allowlist",
    plant "plant-tests-stale" "tests_stale:realtest/ghx.py",
    plant "plant-version" "version_installed",
    plant "plant-miss" "corpus_miss:Lean",
    plant "plant-false" "corpus_false:Pass",
    plant "plant-unwired" "unwired:scripts/codex_job.sh",
    plant "plant-docstring" "unwired:realtest/ghx.py",
    plant "plant-retired-present" "retired_present:dlp_check.py",
    plant "plant-test-missing" "test_missing:test_pruned_exclusion_resends_only_what_the_destination_holds",
    plant "plant-test-failed" "test_failed:test_gitleaks_version",
    plant "plant-authority-schema" "input_malformed:policy/AUTHORITY.toml",
    plant "plant-at-missing" "input_missing:--at",
    plant "plant-future" "version_pin",
    plant "plant-fraction" "version_pin",
    plant "plant-retired-grant" "version_pin",
    plant "plant-reordered" "retired_call:scripts/astra_launch.sh:dlp_check.py",
    plant "plant-missing-LEAK-POLICY-toml" "input_missing:policy/LEAK-POLICY.toml",
    plant "plant-missing-leak-default-8-30-1-toml" "input_missing:policy/leak-default-8.30.1.toml",
    plant "plant-missing-leak-corpus-jsonl" "input_missing:policy/leak-corpus.jsonl",
    plant "plant-missing-AUTHORITY-toml" "input_missing:policy/AUTHORITY.toml",
    plant "plant-missing-DLP-GITLEAKS-toml" "input_missing:evidence/process/leak/DLP-GITLEAKS.toml",
    plant "plant-missing-leak_scan-py" "input_missing:evidence/process/leak/leak_scan.py",
    plant "plant-missing-live-scripts-txt" "input_missing:evidence/process/leak/live-scripts.txt",
    plant "plant-missing-engine-toml" "input_missing:evidence/process/leak/engine.toml",
    plant "plant-missing-TESTS-json" "input_missing:evidence/process/leak/TESTS.json",
    plant "plant-missing-launchers-scripts-codex_job-sh" "input_missing:evidence/process/leak/launchers/scripts/codex_job.sh",
    plant "plant-missing-test-source-hash" "input_malformed:evidence/process/leak/CAPTURE.toml",
    plant "plant-empty-corpus" "input_empty:policy/leak-corpus.jsonl",
    plant "plant-malformed-tests" "input_malformed:evidence/process/leak/TESTS.json",
    plant "plant-unreadable-wrapper" "input_unreadable:evidence/process/leak/leak_scan.py",
    plant "plant-unreviewed" "unreviewed:scripts/codex_job.sh",
    plant "plant-missing-launcher-audit-debt-json" "input_missing:evidence/process/leak/launcher-audit-debt.json"
  ]
  inputs := #["--evidence:process/leak", "--policy:LEAK-POLICY.toml", "--policy:AUTHORITY.toml",
    "--policy:leak-default-8.30.1.toml", "--policy:leak-corpus.jsonl", "--at"]
  causes := #["version_installed", "version_pin", "default_mismatch", "change_ungranted", "change_unapplicable",
    "rules_drift", "rule_missing", "corpus_miss", "corpus_false", "engine_failed", "unwired", "retired_call",
    "retired_present", "tests_stale", "test_missing", "test_failed", "unreviewed"]
  cores := #[("leak_guard", .global core)]
}
end V1.Controls.P06

/-! ## Adapter -/
-- globalAdapter is registered by the frozen fileCoreAdapter over control.cores.
