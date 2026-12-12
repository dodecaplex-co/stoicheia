import V1.Controls.B05
import V1.Tag
import V1.Controls.X10

namespace V1.Controls.B04
open V1 V1.Chain V1.Controls B05

/-! ## Core -/

/-- A lexical scanner of the executable surface, never an execution of candidate code. -/
def executable (p : String) : Bool :=
  p.endsWith ".sh" || p.endsWith ".py" ||
  (p.startsWith ".github/workflows/" && (p.endsWith ".yml" || p.endsWith ".yaml")) ||
  (p.startsWith "v1/" && p.endsWith ".lean") ||
  #["lakefile.toml", "v1/lakefile.toml", "Makefile", "justfile"].contains p

/-- Shell-like words, with comments removed and command boundaries retained. -/
def words (s : String) : Array String := Id.run do
  let mut result := #[]
  let mut word := ""
  let mut quote : Option Char := none
  let mut escaped := false
  let mut comment := false
  for c in s.toList do
    if comment then
      if c == '\n' then comment := false; result := result.push ";"
    else if escaped then
      if c != '\n' then word := word.push c
      escaped := false
    else if c == '\\' && quote != some '\'' then escaped := true
    else if let some q := quote then
      if c == q then quote := none else word := word.push c
    else if c == '"' || c == '\'' then quote := some c
    else if c == '#' && word.isEmpty then comment := true
    else if c.isWhitespace || ";&|(),[]{}".contains c then
      if !word.isEmpty then result := result.push word; word := ""
      if c == '\n' || ";&|()".contains c then result := result.push ";"
    else word := word.push c
  if !word.isEmpty then result := result.push word
  return result

/-- Detect every required shell/gh spelling, including git global options and implicit POST from gh fields. -/
def commandKinds (ws : Array String) : Array String := Id.run do
  let mut kinds := #[]
  for i in [:ws.size] do
    let cmd := ws[i]!
    if cmd != "git" && cmd != "gh" then continue
    let args := (ws.toList.drop (i + 1)).takeWhile (· != ";") |>.toArray
    if cmd == "git" then
      let mut j := 0
      while j < args.size && (args[j]!).startsWith "-" do
        if #["-C", "-c", "--git-dir", "--work-tree", "--namespace"].contains args[j]! then j := j + 2
        else j := j + 1
      let sub := args[j]?.getD ""
      let rest := args.toList.drop (j + 1)
      if sub == "tag" && !(rest.head?.any (fun x => #["-l", "--list", "-v", "--verify"].contains x || x.startsWith "--list=")) then
        kinds := kinds.push "git_tag"
      if sub == "push" && rest.any (fun x => x == "--tags" || x == "--follow-tags" || containsSub x "refs/tags/") then
        kinds := kinds.push "git_push_tags"
      if sub == "update-ref" && rest.any (containsSub · "refs/tags/") then kinds := kinds.push "update_ref"
    else
      let mut j := 0
      while j < args.size && (args[j]!).startsWith "-" do
        if #["-R", "--repo", "--hostname"].contains args[j]! then j := j + 2 else j := j + 1
      if args[j]? == some "release" && args[j+1]? == some "create" then kinds := kinds.push "gh_release"
      if args[j]? == some "api" then
        let mut explicitMethod : Option String := none
        let mut data := false
        for k in [j+1:args.size] do
          let arg := args[k]!
          if #["-X", "--method"].contains arg then explicitMethod := some (args[k + 1]?.getD "POST")
          else if arg.startsWith "--method=" then explicitMethod := some (arg.replace "--method=" "")
          else if arg.startsWith "-X" && arg.length > 2 then explicitMethod := some (String.ofList (arg.toList.drop 2))
          else if #["-f", "-F", "--field", "--raw-field", "--input"].contains arg ||
              arg.startsWith "--field=" || arg.startsWith "--raw-field=" || arg.startsWith "--input=" ||
              (arg.startsWith "-f" && arg.length > 2) || (arg.startsWith "-F" && arg.length > 2) then data := true
        let method := explicitMethod.getD (if data then "POST" else "GET")
        if method != "GET" && method != "HEAD" && args.any (fun x => containsSub x "git/refs" || containsSub x "git/tags") then
          kinds := kinds.push "gh_api_refs"
  return kinds

def scriptKinds (rel txt : String) : Array String := Id.run do
  let tokens := words txt
  let mut result := commandKinds tokens
  if rel.endsWith ".py" || rel.endsWith ".toml" then
    for token in tokens do
      if token.startsWith "git " || token.startsWith "gh " then
        result := result ++ commandKinds (words token)
  return result

/-- Remove Lean comments while retaining strings verbatim; comments cannot manufacture a gate call.
    Review G6 fix 01: a Char literal, a raw string or an interpolation hole cannot flip the literal state of the
    text after it (each hid a following writer from `leanTokens`, which the base's raw split still saw). A Char
    literal holding `"` is written `'\x22'` (the same Char), a raw string as the ordinary literal it denotes, and the
    code of an `s!`/`m!`/`f!` hole is set outside its string, so `declarations` and `leanTokens` see Lean's code. -/
def leanText (s : String) : String := Id.run do
  let cs := s.toList.toArray
  let ch := fun (k : Nat) => cs[k]?.getD ' '
  let mut out := ""
  let mut i := 0
  let mut depth := 0
  let mut quoted := false
  let mut interp := false
  let mut escaped := false
  let mut lineComment := false
  let mut holes : List Nat := []
  while i < cs.size do
    let c := cs[i]!
    let next := ch (i + 1)
    let prev := if i == 0 then ' ' else ch (i - 1)
    if lineComment then
      if c == '\n' then lineComment := false; out := out.push '\n'
    else if depth > 0 then
      if c == '/' && next == '-' then depth := depth + 1; i := i + 1
      else if c == '-' && next == '/' then depth := depth - 1; i := i + 1
      else if c == '\n' then out := out.push '\n'
    else if quoted then
      if escaped then
        out := out.push c
        escaped := false
      else if c == '\\' then
        out := out.push c
        escaped := true
      else if c == '"' then
        out := out.push c
        quoted := false
      else if c == '{' && interp then
        -- An interpolation hole is code: close the literal before it and reopen it after the matching brace.
        out := out ++ "\"{"
        quoted := false
        holes := 0 :: holes
      else out := out.push c
    else if c == '-' && next == '-' then lineComment := true; i := i + 1
    else if c == '/' && next == '-' then depth := 1; i := i + 1; out := out.push ' '
    else if c == '"' then
      out := out.push c
      quoted := true
      interp := prev == '!' && i ≥ 2 && Lean.isIdRest (ch (i - 2))
    else if c == '\'' && !Lean.isIdRest prev then
      -- A Char literal: 'c', or an escape such as '\n', '\"', '\x22', '\u{22}'.
      let close? := if next == '\\' then ((List.range 10).map (· + i + 3)).find? (fun k => ch k == '\'')
        else if ch (i + 2) == '\'' then some (i + 2) else none
      match close? with
      | some j =>
        let body := String.ofList ((List.range (j - i - 1)).map (fun k => ch (i + 1 + k)))
        out := out ++ "'" ++ (if body.any (· == '"') then "\\x22" else body) ++ "'"
        i := j
      | none => out := out.push c
    else if c == 'r' && !Lean.isIdRest prev && (next == '"' || next == '#') then
      -- A raw string r"..." or r#"..."#: no escapes inside, so it is written as the ordinary literal it denotes.
      let hashes := ((List.range (cs.size - i)).takeWhile (fun k => ch (i + 1 + k) == '#')).length
      let start := i + 2 + hashes
      let close? := if ch (i + 1 + hashes) != '"' then none else
        (List.range (cs.size - start)).find? (fun k =>
          ch (start + k) == '"' && (List.range hashes).all (fun h => ch (start + k + 1 + h) == '#'))
      match close? with
      | some k =>
        let body := String.ofList ((List.range k).map (fun m => ch (start + m)))
        out := out ++ "\"" ++ ((body.replace "\\" "\\\\").replace "\"" "\\\"") ++ "\""
        i := start + k + hashes
      | none => out := out.push c
    else if c == '{' && !holes.isEmpty then
      out := out.push c
      holes := (holes.headD 0 + 1) :: holes.tail
    else if c == '}' && !holes.isEmpty then
      if holes.headD 0 == 0 then
        out := out ++ "}\""
        holes := holes.tail
        quoted := true
        interp := true
      else
        out := out.push c
        holes := (holes.headD 0 - 1) :: holes.tail
    else out := out.push c
    i := i + 1
  return out

/-- Strings and code are separated so a string containing tagTree cannot act as a call. -/
def codeAndLiterals (s : String) : String × Array String := Id.run do
  let mut code := ""
  let mut literals := #[]
  let mut quoted := false
  let mut escaped := false
  let mut literal := ""
  for c in s.toList do
    if quoted then
      if escaped then literal := literal.push c; escaped := false
      else if c == '\\' then escaped := true
      else if c == '"' then quoted := false; literals := literals.push literal; literal := ""; code := code ++ " STRING "
      else literal := literal.push c
    else if c == '"' then quoted := true
    else code := code.push c
  return (code, literals)

structure Declaration where
  name : String
  text : String
  deriving Inhabited

/-- Capital-qualified names have the contract's Name form; arbitrary local Lean identifiers have text identities. -/
def declarationAnchor (name : String) : String :=
  if name.toList.head?.any (fun c => 'A' ≤ c && c ≤ 'Z') &&
      name.toList.all (fun c => c.isAlphanum || c == '.' || c == '_' || c == '\'') then name else hashAnchor name

def declarations (txt : String) : Array Declaration := Id.run do
  let mut ns : List String := []
  let mut ds : Array Declaration := #[]
  let mut current : Option Declaration := none
  for line in (leanText txt).splitOn "\n" do
    let (code, _) := codeAndLiterals line
    let ts := (words (trimStr code)).filter (· != ";")
    if ts[0]? == some "namespace" then
      if let some d := current then ds := ds.push d; current := none
      ns := ns ++ [ts[1]?.getD ""]
    else if ts[0]? == some "section" then
      if let some d := current then ds := ds.push d; current := none
      ns := ns ++ [""]
    else if ts[0]? == some "end" then
      if let some d := current then ds := ds.push d; current := none
      ns := ns.dropLast
    else
      -- Attributes may share the definition's line. Do not merge an attributed second writer into the entry.
      let decl? := ts.findIdx? (fun t => #["def", "theorem", "opaque", "abbrev", "instance", "initialize", "builtin_initialize", "run_cmd"].contains t)
      if let some i := decl? then
        if let some d := current then ds := ds.push d
        let raw := ts[i+1]?.getD ""
        let parsedName := String.ofList (raw.toList.takeWhile (fun c => c != '(' && c != ':' && c != '{'))
        let name := if parsedName.isEmpty || #["initialize", "builtin_initialize", "run_cmd"].contains ts[i]! then
            "Anonymous." ++ hashAnchor line else parsedName
        current := some { name := String.intercalate "." ((ns.filter (!·.isEmpty)) ++ [name]), text := line ++ "\n" }
      else if (trimStr line).startsWith "#eval " then
        if let some d := current then ds := ds.push d
        current := some { name := "Command." ++ hashAnchor line, text := line ++ "\n" }
      else if let some d := current then current := some { d with text := d.text ++ line ++ "\n" }
  if let some d := current then ds := ds.push d
  return ds

/-- Locate each process call separately; a benign earlier call cannot shield a later writer. -/
def processRecord (txt : String) : String := Id.run do
  let mut depth := 0
  let mut quoted := false
  let mut escaped := false
  let mut out := ""
  for c in txt.toList do
    if quoted then
      out := out.push c
      if escaped then escaped := false
      else if c == '\\' then escaped := true
      else if c == '"' then quoted := false
    else if c == '{' then depth := depth + 1; out := out.push c
    else if c == '}' then
      if depth > 0 then
        depth := depth - 1
        out := out.push c
        if depth == 0 then return out
    else if depth > 0 then
      out := out.push c
      if c == '"' then quoted := true
  return out

def commandLiteral (record : String) : Option String := do
  -- Identifiers and punctuation are split separately; args may precede cmd in a process record.
  let normalized := (record.replace ":=" " := ").replace "#[" "["
  let ts := words normalized
  let i ← ts.findIdx? (· == "cmd")
  if ts[i+1]? != some ":=" then none else ts[i+2]?

/-- Code identifiers, punctuation and string literals retain separate identities. -/
def leanTokens (txt : String) : Array (String × Bool) := Id.run do
  let mut out := #[]
  let mut word := ""
  let mut quoted := false
  let mut escaped := false
  let mut escapedId := false
  let mut idBody := ""
  for c in (leanText txt).toList do
    if escapedId then
      if c == '»' then
        word := word ++ (if !idBody.isEmpty && idBody.toList.all Lean.isIdRest then idBody else "«" ++ idBody ++ "»")
        escapedId := false
      else idBody := idBody.push c
    else if quoted then
      if escaped then word := word.push c; escaped := false
      else if c == '\\' then escaped := true
      else if c == '"' then out := out.push (word, true); word := ""; quoted := false
      else word := word.push c
    else if c == '"' then
      if !word.isEmpty then out := out.push (word, false); word := ""
      quoted := true
    else if c == '«' then escapedId := true; idBody := ""
    else if Lean.isIdRest c || c == '.' then word := word.push c
    else
      if !word.isEmpty then out := out.push (word, false); word := ""
      if !c.isWhitespace then out := out.push (String.singleton c, false)
  if !word.isEmpty && !quoted && !escapedId then out := out.push (word, false)
  return out

/-- The same deliberately lexical writer vocabulary applies to records and process helpers. -/
def writerLiteral (x : String) : Bool :=
  #["tag", "--tags", "--follow-tags", "release"].contains x || containsSub x "refs/tags/" ||
    containsSub x "git/refs" || containsSub x "git/tags"

def leanSites (d : Declaration) : Array (Bool × Bool) := Id.run do
  let ts := leanTokens d.text
  let mut sites := #[]
  let mut guarded := false
  for i in [:ts.size] do
    let (token, literal) := ts[i]!
    if literal then continue
    if token == "tagRelease" || token.endsWith ".tagRelease" then guarded := true
    if #["IO.Process.spawn", "IO.Process.output", "IO.Process.run"].contains token then
      let mut j := i + 1
      while j < ts.size && ts[j]! != ("{", false) do j := j + 1
      let mut depth := 0
      let mut cmd? : Option String := none
      let mut writer := false
      while j < ts.size do
        let t := ts[j]!
        if t == ("{", false) then depth := depth + 1
        if t == ("}", false) then
          depth := depth - 1
          if depth == 0 then break
        if t == ("cmd", false) && ts[j+1]? == some (":", false) && ts[j+2]? == some ("=", false) then
          if let some (value, true) := ts[j+3]? then cmd? := some value
        if t.2 && writerLiteral t.1 then writer := true
        j := j + 1
      if (cmd? == some "git" || cmd? == some "gh") && writer then sites := sites.push (true, guarded)
    else if token == "runProcTimed" || token.endsWith ".runProcTimed" || token == "runProc" || token.endsWith ".runProc" then
      let mut j := i + 1
      let mut commandParens := 0
      while ts[j]? == some ("(", false) do j := j + 1; commandParens := commandParens + 1
      let some (cmd, true) := ts[j]? | continue
      if cmd != "git" && cmd != "gh" then continue
      j := j + 1
      while commandParens > 0 && ts[j]? == some (")", false) do
        j := j + 1
        commandParens := commandParens - 1
      if commandParens > 0 then continue
      -- A parenthesised array expression may concatenate a variable prefix with literals.
      -- Stop at this argument's closing delimiter, so a later call's literals do not leak in.
      if ts[j]? == some ("#", false) then j := j + 1
      let some (opening, false) := ts[j]? | continue
      let closing := if opening == "[" then "]" else if opening == "(" then ")" else ""
      if closing.isEmpty then continue
      j := j + 1
      let mut depth := 1
      let mut writer := false
      while j < ts.size do
        let t := ts[j]!
        if t == (opening, false) then depth := depth + 1
        if t == (closing, false) then
          depth := depth - 1
          if depth == 0 then break
        if t.2 && writerLiteral t.1 then writer := true
        j := j + 1
      if writer then sites := sites.push (true, guarded)
  return sites

/-- The authoritative production entry is installed code, resolved only from IO.appPath by the frozen helper.
    Fixture mode supplies the spec's small, inert source model instead. -/
def installedEntry (entry : String) : CheckM (Option Declaration) := do
  let some root ← checkerInstallRoot? | throw (inputMissing "checker/" "cannot locate the installed checker")
  if !(← isPathDir (root / "V1")) then throw (inputMissing "checker/V1/" "installed checker sources are missing")
  let rels ← try walkRegularFiles (root / "V1") defaultSkipDirs [] catch _ =>
    throw (inputUnreadable "checker/" "cannot enumerate installed checker sources")
  let mut found : Array Declaration := #[]
  let mut sourceCount := 0
  for rel in rels do
    if rel.endsWith ".lean" then
      sourceCount := sourceCount + 1
      let txt ← ExceptT.mk (readAt root ("V1/" ++ rel) ("checker/V1/" ++ rel))
      found := found ++ (declarations txt).filter (·.name == entry)
  if sourceCount == 0 then throw (inputEmpty "checker/V1/" "installed checker has no Lean sources")
  return if found.size == 1 then found[0]? else none

/-- V1's production digest, with fixture-only packets excluded to avoid a self-referential request hash. -/
def candidateSha (inp : CoreIn) : IO (Except Finding String) := do
  try
    for (rel, kind) in ← walkTreeEntries inp.tree (defaultSkipDirs ++ [".v1-inputs"]) checkerRootSkipDirs do
      if kind != .file then return .error (inputUnreadable rel "nonregular candidate content cannot be bound")
    if !inp.fixtureMode then
      return (← treeSha256 inp.tree).mapError (fun _ => inputUnreadable "tree/" "cannot hash candidate")
    let rels ← walkRegularFiles inp.tree (defaultSkipDirs ++ [".v1-inputs"]) checkerRootSkipDirs
    let mut manifest := ""
    for rel in rels do
      let bytes ← IO.FS.readBinFile (inp.tree / rel)
      manifest := manifest ++ Base.Sha256.digest bytes ++ "  " ++ rel ++ "\n"
    return .ok (sha manifest)
  catch _ => return .error (inputUnreadable "tree/" "cannot hash candidate")

structure TagPath where
  entry : String
  owner : String
  actorType : String
  actorId : Int

/-- Shared by the control and the writer; neither caller interprets policy fields itself. -/
def parseTagPath (txt : String) : Except Finding TagPath := do
  let cfg ← toml "policy/TAG-PATH.toml" txt
  let some entry := valFieldStr? cfg "entry" | throw (inputMalformed "policy/TAG-PATH.toml" "entry required")
  let some owner := valFieldStr? cfg "owner_principal" | throw (inputMalformed "policy/TAG-PATH.toml" "owner_principal required")
  let some actorType := valFieldStr? cfg "actor_type" | throw (inputMalformed "policy/TAG-PATH.toml" "owner actor_type required")
  let some (.int actorId) := valField? cfg "actor_id" | throw (inputMalformed "policy/TAG-PATH.toml" "owner actor_id required")
  if entry.isEmpty || owner.isEmpty || !actorName actorType || actorId < 0 then throw (inputMalformed "policy/TAG-PATH.toml" "invalid tag path policy")
  return { entry, owner, actorType, actorId }

structure TagRequest where
  tag : String
  commit : String
  tree : String
  actor : String
  ruling : String
  requested : Instant

/-- The release request binds both the content digest and the exact lower-case git commit. -/
def parseTagRequest (txt : String) : Except Finding TagRequest := do
  let req ← toml "evidence/release/tag-request.toml" txt
  let reqStr := fun k => match valFieldStr? req k with
    | some s => if s.isEmpty then Except.error (inputMalformed "evidence/release/tag-request.toml" s!"empty {k}") else Except.ok s
    | none => Except.error (inputMalformed "evidence/release/tag-request.toml" s!"missing {k}")
  let tag ← reqStr "tag"
  let commit ← reqStr "commit"
  let tree ← reqStr "tree_sha256"
  let actor ← reqStr "actor"
  let ruling ← reqStr "ruling"
  let requested ← instant "evidence/release/tag-request.toml" (← reqStr "requested_at")
  if !isHexLower64 tree || tag.any Char.isWhitespace then throw (inputMalformed "evidence/release/tag-request.toml" "invalid tag or tree digest")
  if commit.length != 40 || !commit.toList.all (fun c => c.isDigit || ('a' ≤ c && c ≤ 'f')) then
    throw (inputMalformed "evidence/release/tag-request.toml" "commit must be 40 lower-case hex digits")
  return { tag, commit, tree, actor, ruling, requested }

def check (inp : CoreIn) : CheckM (Array Finding) := do
  let auth ← ExceptT.mk inp.authority
  let atTime ← parsed (evaluation inp)
  let cfg ← parsed (parseTagPath (← policy inp "TAG-PATH.toml"))
  let entry := cfg.entry
  let owner := cfg.owner
  let actorType := cfg.actorType
  let actorId := cfg.actorId
  let .str mode ← tagPolicy inp "tag_reexport" | throw (inputMalformed "policy/TAG-POLICY.toml" "reexport mode required")
  if Base.text mode != "at-evaluation" then throw (inputMalformed "policy/TAG-POLICY.toml" "reexport must be at the evaluated act")
  let request ← parsed (parseTagRequest (← evidence inp "release/tag-request.toml"))
  let tag := request.tag
  let tree := request.tree
  let actor := request.actor
  let ruling := request.ruling
  let requested := request.requested
  -- R664.11: the owner's word is X10's `evidence/release/OWNER-WORD.toml`, the release's one owner-word file, read
  -- through X10's parser (`X10.parseOwnerWordToml`). Bytes that are not TOML are malformed input; a word X10's parser
  -- refuses (a key outside its form, one of its keys missing), or a placeholder, pending or short-ruling word, or one
  -- bound to another tree, tag, ruling or owner than the request's, approves nothing (`request_unapproved`).
  let ownerAnchor := "evidence/release/OWNER-WORD.toml"
  let ownerTxt ← evidence inp "release/OWNER-WORD.toml"
  let _ ← parsed (toml ownerAnchor ownerTxt)
  let ownerOk : Bool :=
    match X10.parseOwnerWordToml ownerAnchor ownerTxt with
    | .ok w =>
      w.treeSha256 == tree && w.tag == tag && w.ruling == ruling && w.owner == owner &&
        X10.isValidOwnerRulingId w.ruling && !X10.isPlaceholderOrDryRun w.tag w.ruling w.owner w.words &&
        !X10.isPendingWord w.tag w.owner w.words
    | .error _ => false
  let actual ← ExceptT.mk (candidateSha inp)
  let snapshot ← observationAny inp "release/ruleset-tags.json" "public" ("/rulesets/" ++ (← rulesetSuffix inp))
  if snapshot.status != 200 || !object snapshot.body then throw (inputMalformed "evidence/release/ruleset-tags.json" "invalid ruleset response")
  let exportTime ← parsed (instant "evidence/release/ruleset-tags.json" snapshot.observed_at)
  let mut fs := #[]
  if actor != owner then fs := fs.push (fail "actor_not_owner")
  let grant := s!"tag:{tag}:{String.ofList (tree.toList.take 16)}"
  if !(auth.grants grant).contains ruling || !ownerOk then
    fs := fs.push (fail "request_unapproved")
  if tree != actual then fs := fs.push (fail "request_unbound")
  if !requested.le atTime || !(exportTime.le atTime && atTime.le exportTime) then fs := fs.push (fail "export_not_current")
  let approvedActor := Lean.Json.mkObj [("actor_type", .str actorType), ("actor_id", Lean.toJson actorId.toNat), ("bypass_mode", .str "always")]
  let approved := Lean.Json.mkObj [("bypass_actors", .arr #[approvedActor])]
  let restrictions ← parsed (tagRules snapshot.body approved "evidence/release/ruleset-tags.json")
  if !restrictions.isEmpty then fs := fs.push (fail "ruleset_open")
  let trusted ← if inp.fixtureMode then pure none else installedEntry entry
  if !inp.fixtureMode then
    let sites := trusted.map leanSites |>.getD #[]
    if sites.isEmpty || sites.any (fun site => !site.2) then fs := fs.push (fail "guard_missing")
  let entries ← try walkTreeEntries inp.tree (defaultSkipDirs ++ [".v1-inputs"]) [] catch _ => throw (inputUnreadable "tree/" "cannot enumerate executable inputs")
  let mut entrySeen := false
  let mut entryWriter := false
  for (rel, kind) in entries do
    -- R653.2 (the owner, 26 Nov 2026; review G6 fix 04): the checker's own test fixtures, `v1/testdata/` exactly, are
    -- outside the writer search. They carry B-04's plant models (second writers, legacy gates, helper writers, a plant
    -- release.sh), which made B-04 red on any release tree that carries them. Only that folder: a `testdata` anywhere
    -- else (`v1/testdata2/`, `v1/V1/testdata/`) is searched as before.
    if rel.startsWith "v1/testdata/" then continue
    if !executable rel then continue
    if rel.contains ':' || (keyLint (mkKey "tag_writer" [rel, "script"])).isSome then
      throw (inputMalformed "tree/" s!"executable inventory path is not representable by the v2 key grammar: {rel}")
    if kind != .file then throw (inputUnreadable rel "nonregular executable input")
    let txt ← ExceptT.mk (readAt inp.tree rel rel)
    if rel.endsWith ".lean" then
      for d in declarations txt do
        if d.name == entry then entrySeen := true
        for (_, guarded) in leanSites d do
          if d.name != entry then fs := fs.push (fail "tag_writer" [declarationAnchor d.name, "lean_spawn"])
          else
            entryWriter := true
            if !guarded then fs := fs.push (fail "guard_missing")
            if !inp.fixtureMode && !(trusted.any (fun approved => approved.text == d.text)) then
              fs := fs.push (fail "tag_writer" [declarationAnchor d.name, "lean_spawn"])
    else
      for k in scriptKinds rel txt do fs := fs.push (fail "tag_writer" [rel, k])
  if !entrySeen || !entryWriter then fs := fs.push (fail "guard_missing")
  return fs
where
  rulesetSuffix (inp : CoreIn) : CheckM String := do
    let j ← parsed (json "evidence/release/ruleset-tags.json" (← evidence inp "release/ruleset-tags.json"))
    let some b := field j "body" | throw (inputMalformed "evidence/release/ruleset-tags.json" "missing body")
    return toString (← parsed (rulesetId "evidence/release/ruleset-tags.json" b))

/-- Several sites with the same stable identity are one finding; their count belongs in the message. -/
def coalesce (fs : Array Finding) : Array Finding := Id.run do
  let mut out : Array (Finding × Nat) := #[]
  for f in fs do
    match out.findIdx? (fun row => row.1.key == f.key) with
    | none => out := out.push (f, 1)
    | some i => out := out.set! i (out[i]!.1, out[i]!.2 + 1)
  return out.map fun (f, count) =>
    if count > 1 then { f with msg := s!"{f.msg} ({count} matches)" } else f

def core (inp : CoreIn) : IO CoreOut := do
  match ← (check inp).run with
  | .error f => return CoreOut.ofFindings #[f]
  | .ok fs => return CoreOut.ofFindings (coalesce fs)


def extraPlants : Array PlantDecl := #[
    { check := "tag_path", fixture := "testdata/chain/B-04/plant-legacy-gate", target := "release:v1", key := "guard_missing" },
    { check := "tag_path", fixture := "testdata/chain/B-04/plant-helper-writer", target := "release:v1", key := "tag_writer:V1.Tag.helperWriter:lean_spawn" },
    { check := "tag_path", fixture := "testdata/chain/B-04/plant-request-commit", target := "release:v1", key := "input_malformed:evidence/release/tag-request.toml" },
    { check := "tag_path", fixture := "testdata/chain/B-04/plant-path", target := "release:v1", key := "input_malformed:tree/" },
    { check := "tag_path", fixture := "testdata/chain/B-04/plant-attributed-writer", target := "release:v1", key := "tag_writer:V1.Tag.otherWriter:lean_spawn" },
    { check := "tag_path", fixture := "testdata/chain/B-04/plant-actor", target := "release:v1", key := "actor_not_owner" },
    { check := "tag_path", fixture := "testdata/chain/B-04/plant-unguarded", target := "release:v1", key := "guard_missing" },
    { check := "tag_path", fixture := "testdata/chain/B-04/plant-ruleset-open", target := "release:v1", key := "ruleset_open" },
    { check := "tag_path", fixture := "testdata/chain/B-04/plant-export-old", target := "release:v1", key := "export_not_current" },
    { check := "tag_path", fixture := "testdata/chain/B-04/plant-unapproved", target := "release:v1", key := "request_unapproved" },
    { check := "tag_path", fixture := "testdata/chain/B-04/plant-reorder", target := "release:v1", key := "actor_not_owner" },
    { check := "tag_path", fixture := "testdata/chain/B-04/plant-authority-schema", target := "release:v1", key := "input_malformed:policy/AUTHORITY.toml" },
    { check := "tag_path", fixture := "testdata/chain/B-04/plant-missing-at", target := "release:v1", key := "input_missing:--at" },
    { check := "tag_path", fixture := "testdata/chain/B-04/plant-missing-request", target := "release:v1", key := "input_missing:evidence/release/tag-request.toml" },
    { check := "tag_path", fixture := "testdata/chain/B-04/plant-malformed", target := "release:v1", key := "input_malformed:evidence/release/tag-request.toml" },
    { check := "tag_path", fixture := "testdata/chain/B-04/plant-empty", target := "release:v1", key := "input_empty:evidence/release/tag-request.toml" },
    { check := "tag_path", fixture := "testdata/chain/B-04/plant-unreadable", target := "release:v1", key := "input_unreadable:evidence/release/tag-request.toml" }
]

def control : Control := {
  id := "B-04"
  family := "release"
  scope := "release"
  control := "Tag request binds the owner, guarded writer, tree, authority and fresh ruleset export"
  redWhen := "additional writer, unguarded entry, unapproved or unbound request, open or stale ruleset"
  upstream := "book:I, release-inputs, policy, evaluation, checker; unowned executable/build inputs listed in NOTES.md"
  release := "v1"
  edges := #[{
    id := "tag_path"
    fromPats := #["book:I", "release-inputs", "policy", "evaluation", "checker"]
    toPat := "release:v1"
    check := "tag_path"
    status := .built
    order := 900
  }]
  routes := #[{
    check := "tag_path"
    clean := "testdata/chain/B-04/clean"
    plant := "testdata/chain/B-04/plant-script"
    target := "release:v1"
    key := "tag_writer:scripts/release.sh:git_tag"
  }]
  plants := extraPlants
  inputs := #["tree/** (release content digest)", "v1/**/*.lean", "**/*.sh", "**/*.py", ".github/workflows/*", "**/lakefile.toml", "Makefile", "justfile",
    "--policy:TAG-PATH.toml", "--policy:TAG-POLICY.toml", "--policy:AUTHORITY.toml", "--evidence:release", "--at", "checker/V1/**/*.lean"]
  causes := #["tag_writer", "guard_missing", "actor_not_owner", "request_unapproved", "request_unbound", "ruleset_open", "export_not_current"]
  cores := #[("tag_path", .global core)]
}
end V1.Controls.B04

/-! ## Adapter -/
-- File-tier adapter generated by All.allChecks. No tag is created by this control.
