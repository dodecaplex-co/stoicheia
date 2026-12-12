import V1.Controls.Core
import V1.Controls.Adapt
-- bz begin
import V1.Controls.A53
-- bz end

namespace V1.Controls.E19
open Std.Internal.Parsec
open V1 V1.Chain V1.Controls

/-! ## Core -/

/-- Logical paths are canonical packet-relative paths, never filesystem aliases. -/
def canonicalRel (s : String) : Bool :=
  !s.isEmpty && !s.startsWith "/" && !s.contains '\\' &&
    !s.toList.any Char.isWhitespace &&
    (s.splitOn "/").all (fun p => !p.isEmpty && p != "." && p != "..")

private def readAt (root : System.FilePath) (rel anchor : String) : IO (Except Finding String) := do
  if !canonicalRel rel then return .error (inputMalformed anchor "noncanonical relative path")
  let mut p := root
  for part in rel.splitOn "/" do
    p := p / part
    try
      let md ← p.symlinkMetadata
      if md.type == .symlink then return .error (inputUnreadable anchor "symlink input")
    catch e =>
      match e with
      | .noFileOrDirectory _ _ _ => return .error (inputMissing anchor s!"missing {anchor}")
      | _ => return .error (inputUnreadable anchor s!"cannot inspect {anchor}")
  try
    let md ← p.metadata
    if md.type != .file then return .error (inputUnreadable anchor "input is not a regular file")
    let bytes ← IO.FS.readBinFile p
    let some txt := String.fromUTF8? bytes | return .error (inputUnreadable anchor "input is not UTF-8")
    if bytes.isEmpty then return .error (inputEmpty anchor s!"empty {anchor}")
    return .ok txt
  catch _ => return .error (inputUnreadable anchor s!"cannot read {anchor}")

def finding (cause : String) (anchors : List String := []) : Finding :=
  { key := mkKey cause anchors, msg := mkKey cause anchors }

-- bz begin
/-- Policy data drives every production caller of the read forms. The semantic page
    projection is the default computation; no record or page-row exclusion is implicit. -/
def readNormalization (inp : CoreIn) (required : Bool := false) : IO (Except Finding (Array V1.Exclusion)) := do
  let some root := inp.policy? | if required then return .error (inputMissing "--policy" "normalization policy required") else return .ok semanticPageProjects
  let exists_ ← try
      let _ ← (root / "NORMALIZATION.toml").symlinkMetadata
      pure true
    catch e =>
      if (match e with | .noFileOrDirectory .. => true | _ => false) then pure false
      else return .error (inputUnreadable "policy/NORMALIZATION.toml" "cannot inspect normalization policy")
  if !exists_ && !required then return .ok semanticPageProjects
  let txt ← match ← readPolicy inp "NORMALIZATION.toml" with | .error f => return .error f | .ok s => pure s
  return (parseNormalization txt).mapError (inputMalformed "policy/NORMALIZATION.toml")

/-- The same resolved source/lock feeds unit manifests and the shared audit. -/
def manifestHeath (inp : CoreIn) : IO (Except Finding HeathSource) := do
  let selected ← match inp.heath.dir? with
    | some p => pure (some (p, "--heath"))
    | none =>
      match ← readEvidence inp "reads/heath-1908.lock" with
      | .error f => if keyCause f.key == "input_missing" then pure none else return .error f
      | .ok _ => pure (some (inp.evidence?.get! / "reads/heath-1908.lock", "evidence/reads/heath-1908.lock"))
  let some (path, anchor) := selected | return .ok HeathSource.none
  match ← loadHeathSource inp.tree (some path) with
  | .error _ => return .error (inputMalformed anchor "unusable source/lock")
  | .ok h =>
    if let .lockMap m := h then
      if m.isEmpty then
        let anchor := if ← isRegularFile (path / "heath-1908.lock") then
            anchor ++ "/heath-1908.lock" else anchor
        return .error (inputEmpty anchor "source lock has no rows")
    return .ok h

-- bz end
/-- Root filenames retain path identity, including when their spelling is also a control id. -/
def treePathAnchor (path : String) : String :=
  if path.contains '/' then path else "./" ++ path

private def referenceAnchors (unit kind ref : String) : List String :=
  if ref == unit then [kind]
  else if isUnitId ref then [kind, ref]
  else [kind, hashAnchor ref]

private def declarationAnchor (name : String) : String :=
  if name.startsWith "Elements." then name else hashAnchor name

/-- Anchors follow the read-set's typed content kinds, never a key-lint/hash fallback.
    The target's own unit is omitted. Textual term/page/scan identifiers are deliberately hashed as data;
    an unknown input component is anchored by its original component text, never by a finding key. -/
def componentAnchors (unit key : String) : List String :=
  match key.splitOn ":" with
  | ["file", path] => ["file", treePathAnchor path]
  | ["record", path] => ["record", treePathAnchor path]
  | ["page", path] => ["page", treePathAnchor path]
  | ["facts", ref] => referenceAnchors unit "facts" ref
  | ["cited", ref] => referenceAnchors unit "cited" ref
  | ["overlap", ref] => referenceAnchors unit "overlap" ref
  | ["decl", name] => ["decl", declarationAnchor name]
  | ["stmt", name] => ["stmt", declarationAnchor name]
  | ["axiom", name] => ["axiom", declarationAnchor name]
  | ["term", tag] => ["term", hashAnchor tag]
  | ["heath", page] => ["heath", hashAnchor page]
  | ["scan", volume] => ["scan", hashAnchor volume]
  | ["rubric", "gate"] => ["rubric", "gate"]
  -- bz begin
  | ["rubric", "bookzero"] => ["rubric", "bookzero"]
  -- bz end
  | _ => ["read_set", hashAnchor key]

def componentFinding (unit cause key : String) : Finding := finding cause (componentAnchors unit key)

/-- Strict object parser: rejects duplicate keys, including nested objects. Shared with the answer loader. -/
private partial def strictValue : Std.Internal.Parsec.String.Parser Base.Value := do
  let c ← Std.Internal.Parsec.peek!
  let out ← if c == '{' then do
      Std.Internal.Parsec.skip; Std.Internal.Parsec.String.ws
      let mut pairs : Array (Base.Str × Base.Value) := #[]
      if (← Std.Internal.Parsec.peek!) != '}' then
        repeat
          Std.Internal.Parsec.String.skipChar '"'
          let key ← Lean.Json.Parser.str
          if pairs.any (fun p => Base.text p.1 == key) then fail "duplicate JSON key"
          Std.Internal.Parsec.String.ws; Std.Internal.Parsec.String.skipChar ':'; Std.Internal.Parsec.String.ws
          let v ← strictValue
          pairs := pairs.push (Base.str key, v)
          if (← Std.Internal.Parsec.peek!) != ',' then break
          Std.Internal.Parsec.skip; Std.Internal.Parsec.String.ws
      Std.Internal.Parsec.String.skipChar '}'
      pure (.dict pairs)
    else if c == '[' then do
      Std.Internal.Parsec.skip; Std.Internal.Parsec.String.ws
      let mut xs := #[]
      if (← Std.Internal.Parsec.peek!) != ']' then
        repeat
          xs := xs.push (← strictValue)
          if (← Std.Internal.Parsec.peek!) != ',' then break
          Std.Internal.Parsec.skip; Std.Internal.Parsec.String.ws
      Std.Internal.Parsec.String.skipChar ']'
      pure (.list xs)
    else if c == '"' then do
      Std.Internal.Parsec.skip
      pure (Base.vs (← Lean.Json.Parser.str))
    else if c == 't' then do
      Std.Internal.Parsec.String.skipString "true"; pure (.bool true)
    else if c == 'f' then do
      Std.Internal.Parsec.String.skipString "false"; pure (.bool false)
    else if c == 'n' then do
      Std.Internal.Parsec.String.skipString "null"; pure .null
    else if c == '-' || c.isDigit then do
      let n ← Lean.Json.Parser.num
      match parseJsonStr (toString n) with
      | .ok v => pure v
      | .error e => fail e
    else fail "expected JSON value"
  Std.Internal.Parsec.String.ws
  return out

def strictJson (txt : String) : Except String Base.Value :=
  Std.Internal.Parsec.String.Parser.run (do
    Std.Internal.Parsec.String.ws
    let j ← strictValue
    Std.Internal.Parsec.eof
    return j) txt

/-- A fence line as collect.sh's awk patterns see it: trailing blanks and tabs do not count. -/
private def fenceText (line : String) : String :=
  String.ofList (line.toList.reverse.dropWhile (fun c => c == ' ' || c == '\t')).reverse

/-- Full raw answers hold prose and a fenced gate. Hashing is always over the original answer.
    The production parser (`collect.sh`'s `block`, GATE-v2's output form): the LAST block opened by a line
    ```` ```json gate ```` and closed by a line ```` ``` ````; an unclosed block counts for nothing. The plain
    ```` ```json ```` opener of W01's fixtures is also read, so a stored gate that `collect.sh` would not have
    written still fails on its own (no stored gate, or a gate unequal to this block). -/
def gateFromAnswer (raw : String) : Except String Base.Value := do
  if (trimStr raw).startsWith "{" then return ← strictJson raw
  let mut capturing := false
  let mut buf := ""
  let mut last : Option String := none
  for line in raw.splitOn "\n" do
    let t := fenceText line
    if capturing then
      if t == "```" then
        last := some buf
        capturing := false
      else buf := buf ++ line ++ "\n"
    else if t == "```json gate" || t == "```json" then
      capturing := true
      buf := ""
  let some block := last | throw "no closed ```json gate block"
  strictJson block

/-- Header-only tables are allowed only where the schema explicitly permits an empty set. -/
def tsv (anchor txt : String) (header : Array String) (allowEmpty : Bool := false)
    (emptyFields : Array String := #[]) : Except Finding (Array (Array String)) := do
  let lines := ((txt.replace "\r\n" "\n").splitOn "\n").toArray.filter (fun line => !(trimStr line).isEmpty)
  if lines.isEmpty then throw (inputEmpty anchor "empty table")
  if lines[0]! != String.intercalate "\t" header.toList then throw (inputMalformed anchor "unexpected TSV header")
  let mut out := #[]
  for line in lines.extract 1 lines.size do
    let row := (line.splitOn "\t").toArray
    if row.size != header.size then throw (inputMalformed anchor "invalid TSV row")
    for i in [:row.size] do
      if row[i]!.isEmpty && !emptyFields.contains header[i]! then throw (inputMalformed anchor "invalid TSV row")
    if out.contains row then throw (inputMalformed anchor "duplicate TSV row")
    out := out.push row
  if out.isEmpty && !allowEmpty then throw (inputEmpty anchor "table has no rows")
  return out

-- bz begin
inductive ReadSubject where
  | unit (u : BookIUnit)
  | bookZero
  deriving Inhabited

def ReadSubject.name : ReadSubject → String
  | .unit u => u.short
  | .bookZero => "bookzero"

def ReadSubject.isBookZero : ReadSubject → Bool
  | .bookZero => true
  | _ => false

def ReadSubject.setRel : ReadSubject → String
  | .unit u => s!"reads/read-sets/{u.short}.txt"
  | .bookZero => "reads/bookzero/READ-SET.txt"

def ReadSubject.folder : ReadSubject → String
  | .unit u => s!"reads/folders/{u.short}"
  | .bookZero => "reads/bookzero/folders"

def ReadSubject.gateStem : ReadSubject → String → String
  | .unit u, f => s!"reads/gates/{f}/{u.short}"
  | .bookZero, f => s!"reads/bookzero/gates/{f}"

def ReadSubject.rubric : ReadSubject → String
  | .unit _ => "reads/GATE.md"
  | .bookZero => "reads/bookzero/GATE.md"

-- bz end
structure ReadPacket where
  digest : String
  verdict : String
  readSetText : String
  readSet : Std.HashMap String String
  gate : Base.Value
  answerSha : String
  binding : Base.Value
  completed : Instant
  folder : String
  -- bz begin
  repo : String := ""
  -- bz end
  deriving Inhabited

-- bz begin
def parseSet (unit txt : String) (path? : Option String := none) : Except Finding (Std.HashMap String String) := do
  let anchor := "evidence/" ++ path?.getD s!"reads/read-sets/{unit}.txt"
-- bz end
  let mut m : Std.HashMap String String := {}
  let mut prev? : Option String := none
  for line in txt.splitOn "\n" do
    if line.isEmpty then continue
    let [v, k] := line.splitOn "  " | throw (inputMalformed anchor "expected digest  component")
    let validKey := !k.isEmpty && !k.startsWith " " && !k.endsWith " " &&
      k.toList.all (fun c => !Base.Unicode.isspace c.toNat || c == ' ') &&
      (k.splitOn "  ").length == 1 && !((k.splitOn ":").headD k).contains ' '
    if !validKey then throw (inputMalformed anchor "invalid read-set component key")
    if m.contains k || (prev?.any (fun p => !(p.toUTF8.toList < k.toUTF8.toList))) then
      throw (inputMalformed anchor "duplicate or unsorted component")
    m := m.insert k v
    prev? := some k
  if m.isEmpty then throw (inputEmpty anchor "read set has no keys")
  return m

/-- Load and authenticate the captured answer and every binding, without refreshing any captured byte. -/
-- bz begin
def loadPacket (inp : CoreIn) (subject : ReadSubject) (family : String) : IO (Except Finding ReadPacket) := do
  let unit := subject.name
  let readerRows ← match ← A53.readReaders inp with | .error f => return .error f | .ok rs => pure rs
  let selected := readerRows.filter (fun r => r.unit == unit && r.family == family)
  if selected.size != 1 then
    if subject.isBookZero && selected.isEmpty then return .error (finding "missing_family" [family])
    return .error (inputMalformed "evidence/reads/READERS.tsv" "need one captured reader per subject/family")
  let reader := selected[0]!
  let setRel := subject.setRel
  let setTxt ← match ← readEvidence inp setRel with | .error f => return .error f | .ok s => pure s
  let (digest, storedVerdict) ← if subject.isBookZero then pure (Base.Sha256.digest setTxt.toUTF8, "") else do
    let unitsTxt ← match ← readEvidence inp "reads/UNITS.tsv" with | .error f => return .error f | .ok s => pure s
    let rows ← match tsv "evidence/reads/UNITS.tsv" unitsTxt #["unit", "read_set_digest", "claude", "astra"] with
      | .error f => return .error f | .ok r => pure r
    if (rows.filter (fun r => r[0]! == unit)).size != 1 then
      return .error (inputMalformed "evidence/reads/UNITS.tsv" "missing or duplicate unit row")
    let row := (rows.find? (fun r => r[0]! == unit)).get!
    let digest := row[1]!
    if !isHexLower64 digest then return .error (inputMalformed "evidence/reads/UNITS.tsv" "invalid read-set digest")
    pure (digest, row[if family == "claude" then 2 else 3]!)
  -- bz end
  -- bz begin
  let rs ← match parseSet unit setTxt (some setRel) with | .error f => return .error f | .ok m => pure m
  -- bz end
  if Base.Sha256.digest setTxt.toUTF8 != digest then return .error (finding "set_digest" [family])
  -- bz begin
  let gateRel := subject.gateStem family ++ ".json"
  -- bz end
  let gateTxt ← match ← readEvidence inp gateRel with | .error f => return .error f | .ok s => pure s
  let gate ← match strictJson gateTxt with
    | .error e => return .error (inputMalformed ("evidence/" ++ gateRel) e) | .ok v => pure v
  if !(valDict? gate).isSome || !(valFieldStr? gate "unit").isSome ||
      !(valFieldStr? gate "verdict").isSome ||
      !(valField? gate "complete").any (fun v => match v with | .bool _ => true | _ => false) ||
      !(valField? gate "score").any (fun v => match v with
        | .int n => 0 ≤ n && n ≤ 100
        | .float n => 0.0 ≤ n && n ≤ 100.0
        | _ => false) ||
      !(valField? gate "findings" >>= valDict?).isSome then
    return .error (inputMalformed ("evidence/" ++ gateRel) "invalid gate field types")
  for kind in #["veto", "material", "minor"] do
    if !(valField? gate "findings" >>= fun v => valField? v kind >>= valList?).isSome then
      return .error (inputMalformed ("evidence/" ++ gateRel) "invalid findings arrays")
  -- bz begin
  let verdict := if subject.isBookZero then (valFieldStr? gate "verdict").getD "" else storedVerdict
  let bindRel := subject.gateStem family ++ ".binding.toml"
  -- bz end
  let bindTxt ← match ← readEvidence inp bindRel with | .error f => return .error f | .ok s => pure s
  let binding ← match parseTomlStr bindTxt with
    | .error e => return .error (inputMalformed ("evidence/" ++ bindRel) e) | .ok v => pure v
  for field in #["read_set_sha256", "folder_manifest_sha256", "rubric_sha256", "prompt_sha256", "answer_sha256"] do
    if !(valFieldStr? binding field).any isHexLower64 then
      return .error (inputMalformed ("evidence/" ++ bindRel) s!"invalid {field}")
  let some started := (valFieldStr? binding "started_at").bind parseRfc3339
    | return .error (inputMalformed ("evidence/" ++ bindRel) "invalid started_at")
  -- CONTRACT-READS 2.3, 2.6: the completion time is the binding's `completed_at` (collect.sh writes it once); GATE-v2's
  -- gate block has none, and a gate that carries one must equal the binding's.
  if (valField? gate "completed_at").isSome && (valFieldStr? gate "completed_at").isNone then
    return .error (inputMalformed ("evidence/" ++ gateRel) "invalid completed_at")
  if (valField? binding "completed_at").isSome && (valFieldStr? binding "completed_at").isNone then
    return .error (inputMalformed ("evidence/" ++ bindRel) "invalid completed_at")
  let (doneRel, doneTxt) ← match valFieldStr? gate "completed_at", valFieldStr? binding "completed_at" with
    | some g, some b => if g == b then pure (bindRel, b) else return .error (finding "unbound_answer" [family])
    | none, some b => pure (bindRel, b)
    -- LENIENCY (CONTRACT-READS 2.6, ruling 5): a gate-only completion time, for W01's old fixtures only; it goes
    -- when they are regenerated in the contract's form.
    | some g, none => pure (gateRel, g)
    | none, none => return .error (inputMalformed ("evidence/" ++ bindRel) "missing completed_at")
  let some completed := parseRfc3339 doneTxt
    | return .error (inputMalformed ("evidence/" ++ doneRel) "invalid completed_at")
  if !started.le completed || !(inp.at?.bind parseRfc3339).any (completed.le ·) then
    return .error (finding "unbound_answer" [family])
  if family == "claude" && valFieldStr? binding "model" != some "claude-opus-5-5" then
    return .error (finding "unbound_answer" [family])
  if family == "astra" && !(valFieldStr? binding "model").any (·.startsWith "gpt-") then
    return .error (finding "unbound_answer" [family])
  -- bz begin
  let r := #[reader.unit, reader.family, reader.job, reader.model, reader.startedAt, reader.answerPath, reader.answerSha, reader.promptPath, reader.promptSha]
  -- bz end
  if !canonicalRel r[5]! || !canonicalRel r[7]! then
    return .error (inputMalformed "evidence/reads/READERS.tsv" "noncanonical answer or prompt path")
  let raw ← match ← readEvidence inp r[5]! with | .error f => return .error f | .ok s => pure s
  let answerSha := Base.Sha256.digest raw.toUTF8
  let parsed ← match gateFromAnswer raw with
    | .error e => return .error (inputMalformed ("evidence/" ++ r[5]!) e) | .ok v => pure v
  -- bz begin
  let side ← match ← readEvidence inp (subject.gateStem family ++ ".answer.sha256") with | .error f => return .error f | .ok s => pure (trimStr s)
  -- bz end
  if valFieldStr? binding "read_set_sha256" != some digest || valFieldStr? binding "answer_sha256" != some answerSha ||
      r[6]! != answerSha || side != answerSha || (cjDigest parsed).toOption != (cjDigest gate).toOption ||
      valFieldStr? binding "model" != some r[3]! || valFieldStr? binding "started_at" != some r[4]! then
    return .error (finding "unbound_answer" [family])
  -- bz begin
  if (valFieldStr? binding "unit").any (· != unit) || (valFieldStr? binding "family").any (· != family) ||
      (valFieldStr? binding "job").any (· != reader.job) || (valFieldStr? gate "family").any (· != family) then
    return .error (finding "unbound_answer" [family])
  if subject.isBookZero && (valFieldStr? binding "unit" != some unit ||
      valFieldStr? binding "family" != some family || valFieldStr? binding "job" != some reader.job ||
      (valFieldStr? binding "completed_at").isNone) then return .error (finding "unbound_answer" [family])
  let folder := subject.folder
  -- bz end
  let manifest ← match ← readEvidence inp (folder ++ "/MANIFEST.tsv") with | .error f => return .error f | .ok s => pure s
  if valFieldStr? binding "folder_manifest_sha256" != some (Base.Sha256.digest manifest.toUTF8) then
    return .error (finding "folder" [family])
  let prompt ← match ← readEvidence inp r[7]! with | .error f => return .error f | .ok s => pure s
  if r[7]! != folder ++ "/PROMPT.md" || valFieldStr? binding "prompt_sha256" != some (Base.Sha256.digest prompt.toUTF8) ||
      r[8]! != Base.Sha256.digest prompt.toUTF8 then return .error (finding "unbound_answer" [family])
  -- bz begin
  let rubric ← match ← readEvidence inp subject.rubric with | .error f => return .error f | .ok s => pure s
  -- bz end
  let [_pre, body] := rubric.splitOn "\n<!-- PROMPT BODY -->\n"
    -- bz begin
    | return .error (inputMalformed ("evidence/" ++ subject.rubric) "need exactly one PROMPT BODY marker")
  if (trimStr body).isEmpty then return .error (inputEmpty ("evidence/" ++ subject.rubric) "empty rubric body")
    -- bz end
  if valFieldStr? binding "rubric_sha256" != some (Base.Sha256.digest body.toUTF8) then
    return .error (finding "rubric" [family])
  -- bz begin
  let repo ← if ← isPathDir (inp.evidence?.get! / folder / "repo") then pure (folder ++ "/repo") else pure folder
  return .ok { digest, verdict, readSetText := setTxt, readSet := rs, gate, answerSha, binding, completed, folder, repo }
  -- bz end

structure ReadException where
  unit : String
  key : String
  fromSha : String
  toSha : String
  ruling : String
  expires : String
  deriving Inhabited

/-- Owner ruling labels have their documented R-number spelling. Other C9 identifiers are data hashes,
    not finding-key rewrites; this also keeps untrusted policy text out of key syntax. -/
def rulingAnchor (r : String) : String :=
  if !r.toList.any Char.isWhitespace &&
      (Base.Regex.search (Base.Regex.const "^R[0-9]+(?:[._-][A-Za-z0-9]+)*$") (Base.str r)).isSome then r
  else hashAnchor r

/-- Shared input-level exception validation. An exception authorizes only an exact component transition.
    Event expiry is explicit in policy; date expiry is compared to --at. -/
def exceptions (inp : CoreIn) : IO (Except Finding (AuthorityTable × Array ReadException)) := do
  let auth ← match ← inp.authority with | .error f => return .error f | .ok a => pure a
  let txt ← match ← readPolicy inp "READ-EXCEPTIONS.toml" with | .error f => return .error f | .ok s => pure s
  let doc ← match parseTomlStr txt with
    | .error e => return .error (inputMalformed "policy/READ-EXCEPTIONS.toml" e) | .ok d => pure d
  let some ps := valDict? doc | return .error (inputMalformed "policy/READ-EXCEPTIONS.toml" "expected table")
  if ps.any (fun p => p.1 != "exception" && p.1 != "expired") then
    return .error (inputMalformed "policy/READ-EXCEPTIONS.toml" "unknown policy field")
  let expiredEvents ← match valField? doc "expired" with
    | none => pure #[]
    | some v =>
      let some xs := valList? v | return .error (inputMalformed "policy/READ-EXCEPTIONS.toml" "expired must be a list")
      let some ss := xs.mapM valStr? | return .error (inputMalformed "policy/READ-EXCEPTIONS.toml" "invalid expiry event")
      if ss.any String.isEmpty then return .error (inputMalformed "policy/READ-EXCEPTIONS.toml" "empty expiry event")
      pure ss
  let some arr := valField? doc "exception" >>= valList?
    | return .error (inputMalformed "policy/READ-EXCEPTIONS.toml" "expected exception = [] or [[exception]]")
  let mut result := #[]
  for e in arr do
    let some fields := valDict? e | return .error (inputMalformed "policy/READ-EXCEPTIONS.toml" "bad exception")
    if fields.size != 6 || fields.any (fun p => !["unit", "key", "from_sha256", "to_sha256", "ruling", "until"].contains (p.1)) then
      return .error (inputMalformed "policy/READ-EXCEPTIONS.toml" "exception fields")
    let u := (valFieldStr? e "unit").getD ""
    let k := (valFieldStr? e "key").getD ""
    let a := (valFieldStr? e "from_sha256").getD ""
    let b := (valFieldStr? e "to_sha256").getD ""
    let r := (valFieldStr? e "ruling").getD ""
    let expires := (valFieldStr? e "until").getD ""
    if !isUnitId u || k.isEmpty || !isHexLower64 a || !isHexLower64 b || a == b || r.isEmpty || expires.isEmpty then
      return .error (inputMalformed "policy/READ-EXCEPTIONS.toml" "invalid exception scope/digests")
    if result.any (fun x : ReadException => x.unit == u && x.key == k) then
      return .error (inputMalformed "policy/READ-EXCEPTIONS.toml" "duplicate exception scope")
    let token := s!"read-exception:{u}:{k}:{a}:{b}:{expires}"
    if !(auth.grants token).contains r then return .error (finding "exception_stale" [rulingAnchor r])
    let expired := expiredEvents.contains expires
    let timeExpired := (parseRfc3339 expires).any fun t => (inp.at?.bind parseRfc3339).any (fun evalTime => t.le evalTime)
    if expired || timeExpired || expires == inp.release then return .error (finding "exception_stale" [rulingAnchor r])
    result := result.push ⟨u, k, a, b, r, expires⟩
  return .ok (auth, result)

def covered (es : Array ReadException) (unit key before after : String) : Bool :=
  es.any fun e => e.unit == unit && e.key == key && e.fromSha == before && e.toSha == after

/-- One comparator serves A-51, A-58 and B-65. External values and absent captured inputs never grant. -/
def manifestFindings (unit : String) (old current : Std.HashMap String String) (es : Array ReadException) : Array Finding := Id.run do
  let mut keys : Std.HashSet String := {}
  for (k, _) in old do keys := keys.insert k
  for (k, _) in current do keys := keys.insert k
  let mut fs := #[]
  for k in sortStrs keys.toArray do
    let a := old.getD k "absent"
    let b := current.getD k "absent"
    if b == "<external>" then fs := fs.push (componentFinding unit "external_unchecked" k)
    else if old[k]? != current[k]? && !covered es unit k a b then fs := fs.push (componentFinding unit "void" k)
    if b == "absent" then fs := fs.push (componentFinding unit "unverified" k)
  for e in es do
    if e.unit == unit && !(old[e.key]? == some e.fromSha && current[e.key]? == some e.toSha) then
      fs := fs.push (finding "exception_unused" [rulingAnchor e.ruling])
  return fs

/-- Folder coverage is checked against the captured set, preserving old bytes under an exact carry-over. -/
-- bz begin
structure PlantedFault where
  id : String
  path : String
  plantedSha : String
  trueSha : String
  veto : String
  lines : Array (Nat × Nat)
  deriving Inhabited

def sourcePagePaths? (key : String) : Option (String × String) := do
  let ["heath", tail] := key.splitOn ":" | none
  let [vol, page] := tail.splitOn "-p" | none
  if !vol.startsWith "v" then none else do
    let v ← (String.ofList (vol.toList.drop 1)).toNat?
    let p ← page.toNat?
    if v < 1 || v > 2 || p == 0 then none else
      some (s!"heath-1908/pages/vol{v}/p{pad3 p}.png", s!"heath-1908/text/vol{v}/p{pad3 p}.txt")

def folderFindings (inp : CoreIn) (subject : ReadSubject) (p : ReadPacket)
    (graph : Std.HashMap String GraphNode := {}) (planted : Array PlantedFault := #[]) : IO (Array Finding) := do
  let unit := subject.name
  let repo := if p.repo.isEmpty then p.folder else p.repo
  let normalization ← if subject.isBookZero then pure #[] else
    match ← readNormalization inp with | .error f => return #[f] | .ok e => pure e
  let owner? := match subject with | .unit u => some u | .bookZero => none
  let projection ← match owner? with
    | some u => capturedPageProjection inp.tree (inp.evidence?.get! / repo) u graph
    | none => pure ({} : PageProjection)
-- bz end
  let rel := p.folder ++ "/MANIFEST.tsv"
  let txt ← match ← readEvidence inp rel with | .error f => return #[f] | .ok s => pure s
  let rows ← match tsv ("evidence/" ++ rel) txt #["path", "sha256"] with | .error f => return #[f] | .ok r => pure r
  let mut seen : Std.HashSet String := {}
  let mut fs := #[]
  -- bz begin
  let mut snapshots : Std.HashMap String ByteArray := {}
  -- bz end
  -- Declared reference pages (job bzconfirm, R840.1): for Book Zero, a Heath page that the folder's AXIOMS.md, at its
  -- read-set digest, cites and that no heath: key binds may be handed as reference: a row of the bound MANIFEST.tsv
  -- at its digest, never a read-set element and never coverage. Any other unbound file stays unbound_element.
  let mut references : Std.HashSet String := {}
  if subject.isBookZero then
    if let some want := p.readSet["file:AXIOMS.md"]? then
      if let .ok b := (← A76.readBytes inp.evidence?.get! (repo ++ "/AXIOMS.md") ("evidence/" ++ repo ++ "/AXIOMS.md")) then
        if Base.Sha256.digest b == want then
          if let some txt := String.fromUTF8? b then
            for (v, pg) in axiomsCitedPages txt do
              let key := s!"heath:v{v}-p{pad3 pg}"
              if !p.readSet.contains key then
                if let some (png, text) := sourcePagePaths? key then references := (references.insert png).insert text
  for r in rows do
    let path := r[0]!
    if !canonicalRel path || !isHexLower64 r[1]! || seen.contains path then
      return #[inputMalformed ("evidence/" ++ rel) "invalid/duplicate manifest path"]
    seen := seen.insert path
    -- bz begin
    let bytes ← match ← A76.readBytes inp.evidence?.get! (repo ++ "/" ++ path) ("evidence/" ++ repo ++ "/" ++ path) with
      | .error f => fs := fs.push f; continue | .ok b => pure b
    snapshots := snapshots.insert path bytes
    if Base.Sha256.digest bytes != r[1]! then fs := fs.push (finding "folder" [treePathAnchor path])
    if subject.isBookZero then
      if let some expected := p.readSet["file:" ++ path]? then
        let authorized := planted.any (fun fault => fault.path == path && fault.plantedSha == Base.Sha256.digest bytes && fault.trueSha == expected)
        if expected != Base.Sha256.digest bytes && !authorized then fs := fs.push (finding "folder" [treePathAnchor path])
      else if !p.readSet.toArray.any (fun (k,_) => (sourcePagePaths? k).any (fun pair => pair.1 == path || pair.2 == path)) &&
          !references.contains path then
        fs := fs.push (finding "unbound_element" [treePathAnchor path])
      continue
    let some content := String.fromUTF8? bytes
      | fs := fs.push (inputUnreadable ("evidence/" ++ repo ++ "/" ++ path) "invalid UTF-8 payload"); continue
    -- bz end
    let key := if path.startsWith "review/" then "record:" ++ path else if path.startsWith "book/" then "page:" ++ path else "file:" ++ path
    -- bz begin
    if path == "LEAN-USED.txt" || owner?.any (fun u => notOwnedBy u path) then continue
    if path == "facts.json" then
      let some u := owner? | fs := fs.push (finding "unbound_element" [path]); continue
      let form : Except String (Std.HashMap String String) := do
        factsManifestProjection u (p.readSet.toArray.map (fun (kv : String × String) => kv.1)) (← strictJson content)
      match form with
      | .error e => fs := fs.push (inputMalformed ("evidence/" ++ repo ++ "/facts.json") e)
      | .ok actual =>
        if actual.isEmpty || actual.toArray.any (fun (k, sha) => p.readSet[k]? != some sha) then
          fs := fs.push (finding "folder" [path])
      continue
    let digest := if key.startsWith "record:" then recordTextForm normalization unit content
      else if key.startsWith "page:" then pageFormDigest normalization projection unit content.toUTF8
      else .ok (Base.Sha256.digest content.toUTF8)
    -- bz end
    match p.readSet[key]? with
    | none => fs := fs.push (finding "unbound_element" [treePathAnchor path])
    | some sha => if digest.toOption != some sha then fs := fs.push (finding "folder" [treePathAnchor path])
  -- Every captured own file and page must be in the folder, not merely every listed row bound.
  for (k, _) in p.readSet do
    if k.startsWith "file:" || k.startsWith "record:" || k.startsWith "page:" then
      let path := String.intercalate ":" (k.splitOn ":").tail!
      -- bz begin
      if !seen.contains path then fs := fs.push (finding (if subject.isBookZero then "folder" else "unbound_element") [treePathAnchor path])
      -- bz end
  -- bz begin
  let folderRoot := inp.evidence?.get! / repo
  -- bz end
  let handed ← walkRegularFiles folderRoot [] []
  for path in handed do
    if path != "MANIFEST.tsv" && path != "PROMPT.md" && !seen.contains path then
      fs := fs.push (finding "unbound_element" [treePathAnchor path])
  -- bz begin
  if subject.isBookZero then
    for (key, expected) in p.readSet do
      if let some (png, txt) := sourcePagePaths? key then
        match snapshots[png]?, snapshots[txt]? with
        | some image, some text =>
          if heathPairDigest image text != expected then fs := fs.push (finding "folder" [png])
        | _, _ =>
          if !snapshots.contains png then fs := fs.push (finding "folder" [png])
          if !snapshots.contains txt then fs := fs.push (finding "folder" [txt])
    return fs
  -- bz end
  -- Authenticate the record's content stamps independently of its excluded [review] metadata.
  let recordRel := s!"review/I/{pad2 ((String.ofList (unit.toList.drop 2)).toNat?.getD 0)}.toml"
  let recTxt ← match ← readAt inp.tree recordRel (treePathAnchor recordRel) with | .error f => return fs.push f | .ok s => pure s
  match parseTomlStr recTxt with
  | .error e => fs := fs.push (inputMalformed recordRel e)
  | .ok doc =>
    let stamp := (valField? doc "review").getD .null
    if #["lean", "text", "page", "lemmas", "verdict"].any (fun k => !(valFieldStr? stamp k).any (!·.isEmpty)) then
      fs := fs.push (finding "record_commit_only")
  return fs

def bindingCore (family : String) (inp : CoreIn) (u : BookIUnit) : IO CoreOut := do
  let _ ← match ← exceptions inp with | .error f => return CoreOut.ofFindings #[f] | .ok x => pure x
  -- bz begin
  let p ← match ← loadPacket inp (.unit u) family with | .error f => return CoreOut.ofFindings #[f] | .ok p => pure p
  -- bz end
  -- bz begin
  return CoreOut.ofFindings (← folderFindings inp (.unit u) p)
  -- bz end

structure Facts where
  work : System.FilePath
  built : Bool
  buildTimedOut : Bool
  factsOutcome : StepOutcome
  freshFacts? : Option Base.Value
  deriving Inhabited

/-- Missing or unreadable declared unit inputs are input findings, even when their absence also prevents
    the engine from building a fresh environment. Validate ownership paths before resolving any glob. -/
def ownInputFindings (inp : CoreIn) (u : BookIUnit) : IO (Array Finding) := do
  let some owns := valField? u.json "charter" >>= fun c => valField? c "owns" >>= valList?
    | return #[inputMalformed "units/units.json" "missing unit ownership list"]
  for value in owns do
    let some pat := valStr? value | return #[inputMalformed "units/units.json" "invalid ownership path"]
    let rel := if pat.startsWith "!" then String.ofList (pat.toList.drop 1) else pat
    if !canonicalRel rel then return #[inputMalformed "units/units.json" "noncanonical ownership path"]
  let mut paths := (← resolveOwnedFiles inp.tree u.json) ++
    #[s!"book/I/{pad2 u.num}.md", "docs/reports/overlaps.md", "review/terms.toml"]
  paths := paths.foldl (fun acc p => if acc.contains p then acc else acc.push p) #[]
  let mut fs := #[]
  for rel in paths do
    match ← readAt inp.tree rel (treePathAnchor rel) with
    | .error e => fs := fs.push e
    | .ok txt => if txt.isEmpty then fs := fs.push (inputEmpty rel "empty declared manifest input")
  return fs

private def installedRoot : IO System.FilePath := do
  let app ← IO.FS.realPath (← IO.appPath)
  let some bin := app.parent | throw (IO.userError "checker executable has no parent")
  let some build := bin.parent | throw (IO.userError "invalid checker installation")
  let some lakeDir := build.parent | throw (IO.userError "invalid checker installation")
  let some root := lakeDir.parent | throw (IO.userError "invalid checker installation")
  if !(← isRegularFile (root / "chain/LINKS.toml")) then throw (IO.userError "checker installation missing chain map")
  return root

/-- Fresh graph/facts come from the engine's staged copy. No persistent control cache. -/
-- bz begin
def currentUnitData (inp : CoreIn) (f : Facts) (u : BookIUnit) (requireSourceHeader : Bool := true) :
    IO (Except CoreOut (Std.HashMap String String × Std.HashMap String GraphNode)) := do
  -- bz begin
  let normalization ← match ← readNormalization inp with
    | .error e => return .error (CoreOut.ofFindings #[e])
    | .ok e => pure e
  -- bz end
-- bz end
  let inputs ← ownInputFindings inp u
  if !inputs.isEmpty then
    let mut out := CoreOut.ofFindings inputs
    if f.buildTimedOut then out := out ++ CoreOut.ofTimeout "build" "read manifest build timed out"
    if let .timeout step msg := f.factsOutcome then out := out ++ CoreOut.ofTimeout step msg
    return .error out
  let heathRel := s!"heath/I/{pad2 u.num}.md"
  let sourceTxt ← match ← readAt inp.tree heathRel heathRel with
    | .error e => return .error (CoreOut.ofFindings #[e]) | .ok txt => pure txt
  -- bz begin
  if requireSourceHeader then
    let some (volume, first, last) := sourceHeaderPages? sourceTxt
      | return .error (CoreOut.ofFindings #[inputMalformed heathRel "unit source has no resolvable Heath page header"])
    if volume == 0 || first == 0 || last < first then
      return .error (CoreOut.ofFindings #[inputMalformed heathRel "invalid Heath page range"])
  -- bz end
  if f.buildTimedOut then return .error (CoreOut.ofTimeout "build" "read manifest build timed out")
  match f.factsOutcome with
  | .timeout step msg => return .error (CoreOut.ofTimeout step msg)
  | _ => pure ()
  if !f.built || f.freshFacts?.isNone then return .error (CoreOut.ofFindings #[finding "manifest_failed"])
  if ← pathsOverlapOrSame inp.tree f.work then
    return .error (CoreOut.ofFindings #[inputUnreadable "checker" "Lean work copy overlaps judged tree"])
  -- bz begin
  -- Admission callers validate exceptions. The fresh manifest/graph producer is independent
  -- of carry-over eligibility, so E18 can use its own exact-file exception validator.
  -- bz end
  let root ← try installedRoot catch _ =>
    return .error (CoreOut.ofFindings #[inputUnreadable "checker" "cannot identify the installed checker from its executable"])
  let candidateRoot ← IO.FS.realPath inp.tree
  if candidateRoot.components.isPrefixOf root.components then
    return .error (CoreOut.ofFindings #[inputUnreadable "checker" "installed checker overlaps judged tree"])
  -- Keep generated Lean outside the checker's source tree as well as outside the candidate.
  let parent := root.parent.getD root / ".control-work/E19"
  if ← pathsOverlapOrSame inp.tree parent then
    return .error (CoreOut.ofFindings #[inputUnreadable "checker" "checker scratch overlaps judged tree"])
  try IO.FS.createDirAll parent
  catch _ =>
    try IO.FS.removeDir parent catch _ => pure ()
    return .error (CoreOut.ofFindings #[inputUnreadable "checker" "cannot create private checker scratch"])
  let limit ← resolveStepTimeoutMs "env_audit" inp.timeoutMs? inp.stepTimeouts
  let mk ← runProcTimed "mktemp" #["-d", (parent / "run.XXXXXXXX").toString] none #[] (some limit)
  let scratch := System.FilePath.mk (trimStr mk.stdout)
  let allocated := scratch.parent == some parent && (scratch.fileName.getD "").startsWith "run."
  try
    if mk.timedOut then return .error (CoreOut.ofTimeout "env_audit" "scratch allocation timed out")
    if mk.exitCode != 0 || !allocated then return .error (CoreOut.ofFindings #[finding "manifest_failed"])
    let graph ← match ← dumpReadGraph f.work scratch inp.timeoutMs? inp.stepTimeouts with
      | .error e =>
        if e == "timeout:env_audit" then return .error (CoreOut.ofTimeout "env_audit" "read graph dump timed out")
        return .error (CoreOut.ofFindings #[finding "manifest_failed"])
      | .ok g => pure g
    let gMap ← match parseGraphMap graph with
      | .error _ => return .error (CoreOut.ofFindings #[finding "manifest_failed"]) | .ok g => pure g
    let facts := f.freshFacts?.get!
    let some props := valField? facts "propositions" >>= valList?
      | return .error (CoreOut.ofFindings #[finding "manifest_failed"])
    let mut byRef : Std.HashMap String Base.Value := {}
    let mut byName : Std.HashMap String String := {}
    for entry in props do
      let some ref := valFieldStr? entry "ref" | return .error (CoreOut.ofFindings #[finding "manifest_failed"])
      if byRef.contains ref then return .error (CoreOut.ofFindings #[finding "manifest_failed"])
      byRef := byRef.insert ref entry
      if let some name := valFieldStr? entry "name" then byName := byName.insert ("Elements." ++ name) ref
    for rel in #["docs/reports/overlaps.md", "review/terms.toml"] do
      let txt ← match ← inp.readDeclared rel with | .error e => return .error (CoreOut.ofFindings #[e]) | .ok s => pure s
      if (trimStr txt).isEmpty then return .error (CoreOut.ofFindings #[inputEmpty rel "empty manifest input"])
    let termsTxt ← IO.FS.readFile (inp.tree / "review/terms.toml")
    let terms ← match parseTomlStr termsTxt with
      | .error e => return .error (CoreOut.ofFindings #[inputMalformed "review/terms.toml" e]) | .ok v => pure v
    if !inp.overlapHeadingOk || !inp.overlapParseErrs.isEmpty then
      return .error (CoreOut.ofFindings #[inputMalformed "docs/reports/overlaps.md" "invalid current overlaps catalogue"])
    let overlaps ← parseOverlapRows inp.tree
    -- bz begin
    let heath ← match ← manifestHeath inp with
      | .error f => return .error (CoreOut.ofFindings #[f]) | .ok h => pure h
    -- bz end
    let gateRel := "reads/GATE.md"
    let _ ← match ← readEvidence inp gateRel with | .error e => return .error (CoreOut.ofFindings #[e]) | .ok s => pure s
    let gateHash ← match ← resolveGateRubric inp.tree (some (inp.evidence?.get! / gateRel)) with
      | .error _ => return .error (CoreOut.ofFindings #[inputMalformed "evidence/reads/GATE.md" "invalid gate rubric"])
      | .ok h => pure h
    -- bz begin
    match ← unitManifest inp.tree u (inp.units.foldl (fun n u => max n u.num) 0) byRef byName gMap overlaps (some terms) heath gateHash normalization with
    -- bz end
    | .error _ => return .error (CoreOut.ofFindings #[finding "manifest_failed"])
    -- bz begin
    | .ok m =>
      if m.isEmpty then return .error (CoreOut.ofFindings #[finding "manifest_failed"])
      return .ok (m, gMap)
    -- bz end
  finally
    if allocated then removePathRec scratch
    try IO.FS.removeDir parent catch _ => pure ()

-- bz begin
def currentManifest (inp : CoreIn) (f : Facts) (u : BookIUnit) : IO (Except CoreOut (Std.HashMap String String)) := do
  return (← currentUnitData inp f u).map (·.1)

-- bz end
/-- A-86 part 8's digest binding is outside AUTHORITY's C9 schema. The provisional packet schema is
    documented in NOTES.md for reconciliation with X08; no TSV authority fallback is accepted. -/
def authorityExport (inp : CoreIn) : IO (Except Finding Unit) := do
  let anchor := "evidence/reads/authority-export.toml"
  let txt ← match ← readEvidence inp "reads/authority-export.toml" with | .error e => return .error e | .ok s => pure s
  let doc ← match parseTomlStr txt with | .error e => return .error (inputMalformed anchor e) | .ok v => pure v
  let some fields := valDict? doc | return .error (inputMalformed anchor "invalid authority export")
  if fields.size != 3 || valFieldStr? doc "schema" != some "stoicheia.authority-export/1" then
    return .error (inputMalformed anchor "authority export schema")
  let policy ← match ← readPolicy inp "AUTHORITY.toml" with | .error e => return .error e | .ok s => pure s
  let source ← match ← readEvidence inp "reads/authority-register.jsonl" with | .error e => return .error e | .ok s => pure s
  if valFieldStr? doc "authority_sha256" != some (Base.Sha256.digest policy.toUTF8) ||
      valFieldStr? doc "register_sha256" != some (Base.Sha256.digest source.toUTF8) then
    return .error (inputMalformed anchor "authority export digest mismatch")
  let rows := splitNonEmptyLines source
  if rows.isEmpty then return .error (inputEmpty "evidence/reads/authority-register.jsonl" "source register has no rows")
  for line in rows do
    if !((strictJson line).toOption >>= valDict?).isSome then
      return .error (inputMalformed "evidence/reads/authority-register.jsonl" "malformed source register")
  return .ok ()

/-- One owner settlement named by its unit, its family, its item and its ruling, each as `OWNER-SETTLED.tsv` writes it. -/
structure PlannedSettlement where
  unit : String
  family : String
  item : String
  ruling : String
  deriving Repr, Inhabited

/-- The owner's ruling R725.3 (a reviewed change to E-19): the one I.45 settlement the readers' holds file plans,
    gofaster7's `stages/HOLDS.tsv` row `I.45 astra B R655.2` (Astra's veto B under R655.2, "the short derivation uses
    only Euclid's own premises", triage D6). Only a settlement equal to it in all four fields (family `astra`, not
    `both`) escapes `prohibited_settlement`, and only its dotted ruling id passes the ruling-shape check
    (`captain_selection`); every check after those still applies to it. Every other I.45, I.47 or I.48 settlement
    stays prohibited. -/
def plannedI45Settlement : PlannedSettlement :=
  { unit := "I.45", family := "astra", item := "veto B", ruling := "R655.2" }

/-- Is `s` the planned settlement `plannedI45Settlement`, field for field? -/
def isPlannedSettlement (s : Settlement) : Bool :=
  s.unit == plannedI45Settlement.unit && s.family == plannedI45Settlement.family &&
    s.item == plannedI45Settlement.item && s.ruling == plannedI45Settlement.ruling

/-- C9 authority, read identity, evidence regex, bound bytes, and post-read timing all hold together. -/
def acceptedSettlements (inp : CoreIn) (unit family : String) (p : ReadPacket)
    -- bz begin
    (auth : AuthorityTable) (boundScope? : Option (Std.HashSet String) := none) : IO (Array Settlement × Array Finding) := do
    -- bz end
  let rel := "reads/settled/OWNER-SETTLED.tsv"
  let txt ← match ← readEvidence inp rel with | .error e => return (#[], #[e]) | .ok s => pure s
  match tsv ("evidence/" ++ rel) txt #["unit", "family", "read", "item", "ground", "match", "ruling", "words", "bound"] true #["ruling", "words"] with
  | .error e => return (#[], #[e]) | .ok _ => pure ()
  let all ← match ← parseSettledTsv (inp.evidence?.get! / rel) with
    | .error e => return (#[], #[inputMalformed ("evidence/" ++ rel) e]) | .ok a => pure a
  let mut good := #[]
  let mut fs := #[]
  for s in all do
    if s.unit != unit || !(s.family == family || s.family == "both") then continue
    if s.item.startsWith "veto " && !#["veto A", "veto B", "veto C", "veto D", "veto E"].contains s.item then
      fs := fs.push (inputMalformed ("evidence/" ++ rel) "unknown veto item")
      continue
    let item := if s.item.startsWith "veto " then "veto:" ++ String.ofList (s.item.toList.drop 5) else "supply"
    let anchors := [family, item]
    -- R725.3: the planned settlement alone is not prohibited, and its ruling `R655.2` alone may carry a dot; it goes
    -- on to the authority checks below like any other row.
    let planned := isPlannedSettlement s
    let bad := if ["I.45", "I.47", "I.48"].contains unit && !planned then some "prohibited_settlement"
      else if unit == "I.43" && ["R353", "R369", "R437", "R453", "R458"].contains s.ruling then some "prohibited_rebind"
      else if (!planned && (!s.ruling.startsWith "R" || (String.ofList (s.ruling.toList.drop 1)).isEmpty ||
          !(String.ofList (s.ruling.toList.drop 1)).toList.all Char.isDigit)) || (trimStr s.words).isEmpty then some "captain_selection"
      else none
    if let some cause := bad then fs := fs.push (finding cause anchors); continue
    let some row := auth.rows.find? (·.id == s.ruling)
      | fs := fs.push (finding "authority_unknown" anchors); continue
    let token := s!"settle:{s.ruling}:{unit}:{String.ofList (p.answerSha.toList.take 16)}"
    if !row.grants.contains token then fs := fs.push (finding "authority_unrelated" anchors); continue
    if !(auth.grants token).contains s.ruling then fs := fs.push (finding "authority_stale" anchors); continue
    if !p.completed.le row.atInstant then fs := fs.push (finding "authority_predates_read" anchors); continue
    match ← authorityExport inp with
    | .error e => fs := fs.push e; continue
    | .ok _ => pure ()
    if s.readSha != p.answerSha then fs := fs.push (finding "not_clear" [item]); continue
    -- bz begin
    if boundScope?.any (fun scope => s.bound.any (fun pair => !scope.contains pair.1)) then
      fs := fs.push (inputMalformed ("evidence/" ++ rel) "settlement bound path is outside the audit read set")
      continue
    -- bz end
    if (← checkBoundFiles inp.tree s.bound).isSome then fs := fs.push (finding "not_clear" [item]); continue
    good := good.push s
  return (good, fs)

/-- Strict gate shape and substantive eligibility. A malformed boolean can never mean 'no veto'. -/
def gateFindings (inp : CoreIn) (unit family : String) (p : ReadPacket) (auth : AuthorityTable) : IO (Array Finding) := do
  let mut fs : Array Finding := #[]
  let gate := p.gate
  if valFieldStr? gate "unit" != some unit then fs := fs.push (finding "gate_invalid" ["unit"])
  if valField? gate "complete" != some (.bool true) then fs := fs.push (finding "gate_invalid" ["complete"])
  let verdict := (valFieldStr? gate "verdict").getD ""
  if verdict != p.verdict || !["CLEAR", "NOT CLEAR"].contains verdict then fs := fs.push (finding "gate_invalid" ["verdict"])
  let some vets := valField? gate "vetoes" >>= valDict?
    | return fs.push (finding "gate_invalid" ["vetoes"])
  if vets.size != 5 || #["A", "B", "C", "D", "E"].any (fun v => !(vets.any (fun x => x.1 == v))) then
    fs := fs.push (finding "gate_invalid" ["vetoes"])
  let mut active : Array (String × Array String) := #[]
  let mut untested : Array String := #[]
  for (v, detail) in vets do
    if !#["A", "B", "C", "D", "E"].contains v then continue
    let item := "veto:" ++ v
    let fires? : Option Bool := match valField? detail "fires" with | some (.bool b) => some b | _ => none
    match fires? with
    | some false => pure ()
    | some true =>
      let ev := (valFieldStr? detail "evidence").getD ""
      if (trimStr ev).isEmpty then fs := fs.push (finding "gate_invalid" [item])
      active := active.push ("veto " ++ v, #[ev] ++ findingProseForVeto gate (v))
    | none => fs := fs.push (finding "gate_invalid" [item])
    -- CONTRACT-READS 2.6 (GATE-v2): `tested` is a boolean; a veto that fires untested is invalid, and an untested
    -- veto cannot support CLEAR.
    match valField? detail "tested" with
    | some (.bool true) => pure ()
    | some (.bool false) =>
      if fires? == some true then fs := fs.push (finding "gate_invalid" [item]) else untested := untested.push item
    -- LENIENCY (CONTRACT-READS 2.6, ruling 5): an absent `tested`, for W01's old fixtures only; it goes when they
    -- are regenerated in GATE-v2's form.
    | none => pure ()
    | some _ => fs := fs.push (finding "gate_invalid" [item])
  let some supplies := valField? gate "supply" >>= valList?
    | return fs.push (finding "gate_invalid" ["supply"])
  for s in supplies do
    -- CONTRACT-READS 2.6 (GATE-v2): `blocks` is JSON null or one veto letter; `blocks_score` a required boolean;
    -- either blocking prevents CLEAR. Anything else is an invalid supply row, never "not blocking".
    let blocks? : Option String ← match valField? s "blocks" with
      | some .null => pure none
      | some (.str b) =>
        if #["A", "B", "C", "D", "E"].contains (Base.text b) then pure (some (Base.text b))
        else fs := fs.push (finding "gate_invalid" ["supply"]); continue
      | _ => fs := fs.push (finding "gate_invalid" ["supply"]); continue
    let blocksScore ← match valField? s "blocks_score" with
      | some (.bool b) => pure b
      | _ => fs := fs.push (finding "gate_invalid" ["supply"]); continue
    if blocks?.isSome || blocksScore then
      let id := (valFieldStr? s "id").getD ""
      if id.isEmpty then fs := fs.push (finding "gate_invalid" ["supply"])
      active := active.push (id, #[s!"{id} {(valFieldStr? s "need").getD ""} {(valFieldStr? s "for").getD ""} {blocks?.getD ""}"])
  let (accepted, settleFs) ← acceptedSettlements inp unit family p auth
  fs := fs ++ settleFs
  if verdict == "CLEAR" && !active.isEmpty then fs := fs.push (finding "gate_invalid" ["clear_with_veto"])
  if verdict == "CLEAR" then
    for item in untested do
      let f := finding "gate_invalid" [item]
      if !fs.any (·.key == f.key) then fs := fs.push f
  if verdict == "NOT CLEAR" then
    if active.isEmpty then fs := fs.push (finding "not_clear")
    for (item, prose) in active do
      let cands := accepted.filter (fun s => s.item == item || (!item.startsWith "veto " && s.item == "supply"))
      match ← checkSettlementMatch inp.tree (some p.answerSha) prose cands with
      | .ok _ => pure ()
      | .error _ =>
        let anchor := if item.startsWith "veto " then item.replace " " ":" else "supply"
        fs := fs.push (finding "not_clear" [anchor])
  return fs

def gateCore (family : String) (inp : CoreIn) (f : Facts) (u : BookIUnit) : IO CoreOut := do
  let (auth, es) ← match ← exceptions inp with | .error e => return CoreOut.ofFindings #[e] | .ok a => pure a
  -- bz begin
  let p ← match ← loadPacket inp (.unit u) family with | .error e => return CoreOut.ofFindings #[e] | .ok p => pure p
  -- bz end
  let gates ← gateFindings inp u.short family p auth
  -- bz begin
  let (m, graph) ← match ← currentUnitData inp f u with | .error o => return CoreOut.ofFindings gates ++ o | .ok m => pure m
  -- bz begin
  let folders ← folderFindings inp (.unit u) p graph
  -- bz end
  -- bz end
  return CoreOut.ofFindings (gates ++ folders ++ manifestFindings u.short p.readSet m es)

/-- A-51's binding edge performs the same fresh comparison as A-58, independently of gate eligibility. -/
def boundCore (family : String) (inp : CoreIn) (f : Facts) (u : BookIUnit) : IO CoreOut := do
  let (_, es) ← match ← exceptions inp with | .error e => return CoreOut.ofFindings #[e] | .ok a => pure a
  -- bz begin
  let p ← match ← loadPacket inp (.unit u) family with | .error e => return CoreOut.ofFindings #[e] | .ok p => pure p
  -- bz end
  -- bz begin
  let (m, graph) ← match ← currentUnitData inp f u with | .error o => return o | .ok m => pure m
  -- bz begin
  let folders ← folderFindings inp (.unit u) p graph
  -- bz end
  -- bz end
  return CoreOut.ofFindings (folders ++ manifestFindings u.short p.readSet m es)

def unitClearCore (inp : CoreIn) (u : BookIUnit) : IO CoreOut := do
  let (auth, _) ← match ← exceptions inp with | .error e => return CoreOut.ofFindings #[e] | .ok a => pure a
  let mut fs := #[]
  let mut digests := #[]
  for fam in #["claude", "astra"] do
    -- Compare the two captured bindings even when one no longer agrees with UNITS.tsv.
    -- loadPacket still rejects that mismatch independently on the family's own edge.
    match ← readEvidence inp s!"reads/gates/{fam}/{u.short}.binding.toml" with
    | .ok txt =>
      if let .ok binding := parseTomlStr txt then
        if let some d := valFieldStr? binding "read_set_sha256" then
          if isHexLower64 d then digests := digests.push d
    | .error _ => pure ()
    -- bz begin
    match ← loadPacket inp (.unit u) fam with
    -- bz end
    | .error e =>
      -- I1 step 30: a family whose own gate file is absent is the missing family itself: one finding, the
      -- absent path in its message. Astra's E1 fix 01 rejects a route plant that fails on a prerequisite beside
      -- its key, and W01's plant-family is exactly this case. Any other packet error stays beside missing_family.
      if e.key == s!"input_missing:evidence/reads/gates/{fam}/{u.short}.json" then
        fs := fs.push { finding "missing_family" [fam] with msg := s!"missing_family:{fam}: {e.msg}" }
      else fs := fs ++ #[finding "missing_family" [fam], e]
    | .ok p =>
      fs := fs ++ (← gateFindings inp u.short fam p auth)
  if digests.size == 2 && digests[0]! != digests[1]! then fs := fs.push (finding "split_read_set")
  return CoreOut.ofFindings fs

def readBindingCore (inp : CoreIn) (f : Facts) (u : BookIUnit) : IO CoreOut := do
  let (_, es) ← match ← exceptions inp with | .error e => return CoreOut.ofFindings #[e] | .ok a => pure a
  let mut fs := #[]
  let mut packets := #[]
  -- bz begin
  let (m, graph) ← match ← currentUnitData inp f u with | .error o => return o | .ok m => pure m
  -- bz end
  for fam in #["claude", "astra"] do
    -- bz begin
    let p ← match ← loadPacket inp (.unit u) fam with | .error e => fs := fs.push e; continue | .ok p => pure p
    -- bz end
    for (k, v) in p.readSet do
      if !#["file:", "record:", "page:", "facts:", "cited:", "decl:", "stmt:", "axiom:", "overlap:", "term:", "heath:", "scan:", "rubric:"].any (fun pref => k.startsWith pref) ||
          !(v == "absent" || isHexLower64 v) then fs := fs.push (componentFinding u.short "commit_binding" k)
    -- bz begin
    -- bz begin
    fs := fs ++ (← folderFindings inp (.unit u) p graph)
    -- bz end
    -- bz end
    packets := packets.push p
  -- bz begin
  -- The fresh data above is shared by both family comparisons.
  -- bz end
  for p in packets do fs := fs ++ manifestFindings u.short p.readSet m es
  return CoreOut.ofFindings fs

/-- B-65's per-family retained identity. A job label or refreshed sidecar alone is not a replacement read. -/
structure RetainedRead where
  answerSha : String
  readSetSha : String
  folderSha : String
  promptSha : String
  rubricSha : String
  startedAt : String
  deriving BEq, Inhabited

/-- Pure comparison for an engine that supplies base/head read outcomes. Kept separate because the frozen
    adapter exposes no base context; see NOTES.md, Contract gaps. -/
def invalidationFindings (unit : String) (before after : RetainedRead)
    (baseSet headSet : Std.HashMap String String) (es : Array ReadException)
    (baseGreen headGreen sameEligibility onlyVoid : Bool) : Array Finding := Id.run do
  -- A refreshed timestamp/sidecar cannot turn the same raw answer into a new read.
  if before.answerSha != after.answerSha && before.startedAt != after.startedAt then return #[]
  let changed := manifestFindings unit baseSet headSet es
  let voids := changed.filter (fun f => keyCause f.key == "void")
  if headGreen && !voids.isEmpty then
    return voids.map (fun f => { f with key := "under_invalidated:" ++ String.intercalate ":" (f.key.splitOn ":").tail! })
  if before == after && baseGreen && !headGreen && sameEligibility && onlyVoid && changed.isEmpty then
    return #[finding "over_invalidated"]
  return #[]

/-- Split records are evidence of showing, not an implicit settlement or permission to select a family. -/
def splitsCore (inp : CoreIn) : IO CoreOut := do
  if inp.units.isEmpty then
    return CoreOut.ofFindings #[inputEmpty "units/units.json" "no Book I units to compare"]
  let (auth, _) ← match ← exceptions inp with | .error e => return CoreOut.ofFindings #[e] | .ok a => pure a
  let txt ← match ← readEvidence inp "reads/SPLITS.tsv" with | .error e => return CoreOut.ofFindings #[e] | .ok s => pure s
  let rows ← match tsv "evidence/reads/SPLITS.tsv" txt #["unit", "read_set_digest", "claude", "astra", "shown", "shown_at"] true #["shown", "shown_at"] with
    | .error e => return CoreOut.ofFindings #[e] | .ok r => pure r
  let mut fs := #[]
  for u in inp.units do
    -- bz begin
    let c ← match ← loadPacket inp (.unit u) "claude" with | .error e => fs := fs.push e; continue | .ok p => pure p
    -- bz end
    -- bz begin
    let a ← match ← loadPacket inp (.unit u) "astra" with | .error e => fs := fs.push e; continue | .ok p => pure p
    -- bz end
    for (fam, p) in #[("claude", c), ("astra", a)] do
      let (_, invalid) ← acceptedSettlements inp u.short fam p auth
      fs := fs ++ invalid.map (fun f => { f with key := f.key ++ ":" ++ u.short })
      if p.verdict == "CLEAR" && valFieldStr? p.gate "verdict" == some "NOT CLEAR" then
        let gateFs ← gateFindings inp u.short fam p auth
        if gateFs.any (fun f => keyCause f.key == "not_clear") then
          fs := fs.push (finding "cleared_by_selection" [fam, "split", u.short])
    let cv := (valFieldStr? c.gate "verdict").getD ""
    let av := (valFieldStr? a.gate "verdict").getD ""
    if c.digest == a.digest && cv != av && [cv, av].contains "CLEAR" && [cv, av].contains "NOT CLEAR" then
      let selected := rows.filter (fun r => r[0]! == u.short && r[1]! == c.digest)
      if selected.isEmpty then fs := fs.push (finding "hidden" ["both", "split", u.short])
      else if selected.size != 1 then fs := fs.push (inputMalformed "evidence/reads/SPLITS.tsv" "duplicate split")
      else
        let r := selected[0]!
        let shown := parseRfc3339 r[5]!
        if r[2]! != cv || r[3]! != av || (trimStr r[4]!).isEmpty || r[4]! == "-" ||
            !shown.any (fun t => c.completed.le t && a.completed.le t && auth.evalAt?.any (t.le ·)) then
          fs := fs.push (finding "not_shown" ["both", "split", u.short])
  return CoreOut.ofFindings fs

/-- Packet roots and own-unit inputs; unresolved cross-unit dependencies are listed in NOTES.md. -/
def gateFrom : Array String := #["text:u", "statement:u", "proof:u", "facts:u", "record:u", "page:u", "commentary:u", "figures:u", "overlaps", "foundations", "policy", "evaluation", "evidence", "rubric", "readfolder:u", "heath:u", "index"]

def allCauses : Array String := #["void", "set_digest", "unbound_answer", "folder", "rubric", "external_unchecked", "exception_unused", "exception_stale", "unverified", "unbound_element", "record_commit_only", "manifest_failed", "gate_invalid", "not_clear", "missing_family", "split_read_set", "commit_binding", "under_invalidated", "over_invalidated", "hidden", "not_shown", "cleared_by_selection", "captain_selection", "authority_unknown", "authority_stale", "authority_unrelated", "authority_predates_read", "prohibited_settlement", "prohibited_rebind"]

def control : Control := {
  id := "E19", family := "edition", scope := "unit"
  control := "Read, family 1: CLEAR and bound to the current bytes"
  redWhen := "void, NOT CLEAR, or missing", upstream := "E01-E18", release := "v1"
  folds := #["A-51", "A-58", "A-86"]
  note := "Claude Code family claude; shared A-51/A-58 comparator. B-65 read_binding is hosted here; grade_binding belongs to X09. Fresh manifests are tier lean."
  edges := #[
    { id := "reads_bound_claude", fromPats := gateFrom, toPat := "read:u:claude", check := "reads_bound_claude", status := .built, order := 400 },
    { id := "read_gate_claude", fromPats := gateFrom, toPat := "read:u:claude", check := "read_gate_claude", status := .built, order := 410 },
    { id := "unit_clear", fromPats := #["read:u:claude", "read:u:astra", "evidence", "policy", "evaluation"], toPat := "clear:u", check := "unit_clear", status := .built, order := 420 },
    { id := "reads_splits", fromPats := #["read:u:claude", "read:u:astra", "evidence", "policy", "evaluation"], toPat := "wholebook:I", check := "reads_splits", status := .built, order := 430 },
    { id := "read_binding", fromPats := #["read:u:claude", "read:u:astra", "readfolder:u", "rubric", "evidence", "policy", "evaluation", "record:u", "foundations", "overlaps", "heath:u", "statement:u", "facts:u", "text:u", "proof:u", "page:u", "commentary:u", "figures:u", "index"], toPat := "clear:u", check := "read_binding", status := .built, order := 440 }
  ]
  routes := #[
    { check := "reads_bound_claude", clean := "testdata/chain/E19/clean", plant := "testdata/chain/E19/plant-unbound-answer", target := "read:I.1:claude", key := "unbound_answer:claude" },
    { check := "read_gate_claude", clean := "testdata/chain/E19/clean", plant := "testdata/chain/E19/plant-void", target := "read:I.1:claude", key := "void:file:Elements/BookI/Prop01.lean" },
    { check := "unit_clear", clean := "testdata/chain/E19/clean", plant := "testdata/chain/E19/plant-family", target := "clear:I.1", key := "missing_family:astra" },
    { check := "reads_splits", clean := "testdata/chain/E19/clean", plant := "testdata/chain/E19/plant-hidden", target := "wholebook:I", key := "hidden:both:split:I.1" },
    { check := "read_binding", clean := "testdata/chain/E19/clean", plant := "testdata/chain/E19/plant-element", target := "clear:I.1", key := "unbound_element:figures/I/01-idea.svg" },
    -- R725.3: the planned I.45 settlement, granted after the read, is accepted; without its grant the authority refuses it.
    { check := "reads_splits", clean := "testdata/chain/E19/clean-i45-planned", plant := "testdata/chain/E19/plant-i45-planned-no-grant", target := "wholebook:I", key := "authority_unrelated:astra:veto:B:I.45" }
  ]
  plants := #[
    { check := "reads_splits", fixture := "testdata/chain/E19/plant-prohibited-rebind", target := "wholebook:I", key := "prohibited_rebind:astra:veto:E:I.43" },
    { check := "reads_splits", fixture := "testdata/chain/E19/plant-prohibited-settlement", target := "wholebook:I", key := "prohibited_settlement:astra:veto:B:I.45" },
    { check := "reads_splits", fixture := "testdata/chain/E19/plant-authority-stale", target := "wholebook:I", key := "authority_stale:astra:veto:B:I.1" },
    -- R725.3: the planned settlement but one field stays prohibited.
    { check := "reads_splits", fixture := "testdata/chain/E19/plant-i45-planned-veto-a", target := "wholebook:I", key := "prohibited_settlement:astra:veto:A:I.45" },
    { check := "reads_splits", fixture := "testdata/chain/E19/plant-i45-planned-both", target := "wholebook:I", key := "prohibited_settlement:astra:veto:B:I.45" },
    { check := "reads_splits", fixture := "testdata/chain/E19/plant-i45-planned-r655", target := "wholebook:I", key := "prohibited_settlement:astra:veto:B:I.45" },
    { check := "reads_splits", fixture := "testdata/chain/E19/plant-i47-planned", target := "wholebook:I", key := "prohibited_settlement:astra:veto:B:I.47" },
    -- bz begin
    { check := "reads_bound_claude", fixture := "testdata/chain/E19/plant-bookzero-statement", target := "read:I.1:claude", key := "void:stmt:Elements.existsPoint" },
    { check := "reads_bound_claude", fixture := "testdata/chain/E19/plant-bookzero-def", target := "read:I.1:claude", key := "void:decl:Elements.bzNumber" },
    { check := "reads_bound_claude", fixture := "testdata/chain/E19/plant-bookzero-notation", target := "read:I.1:claude", key := "void:decl:Elements.bzNotation" },
    { check := "reads_bound_claude", fixture := "testdata/chain/E19/plant-decl-layout", target := "read:I.1:claude", key := "void:decl:Elements.BookI.wf" },
    -- bz end
    { check := "read_binding", fixture := "testdata/chain/E19/plant-commit", target := "clear:I.1", key := "commit_binding:file:Elements/BookI/Prop01.lean" },
    { check := "reads_bound_claude", fixture := "testdata/chain/E19/plant-gate-edited", target := "read:I.1:claude", key := "unbound_answer:claude" },
    { check := "reads_bound_claude", fixture := "testdata/chain/E19/plant-regenerated", target := "read:I.1:claude", key := "unbound_answer:claude" },
    { check := "reads_bound_claude", fixture := "testdata/chain/E19/plant-no-heath", target := "read:I.1:claude", key := "external_unchecked:heath:" ++ hashAnchor "v1-p242" },
    { check := "reads_bound_claude", fixture := "testdata/chain/E19/plant-authority-schema", target := "read:I.1:claude", key := "input_malformed:policy/AUTHORITY.toml" },
    { check := "reads_bound_claude", fixture := "testdata/chain/E19/plant-at", target := "read:I.1:claude", key := "input_missing:--at" },
    { check := "reads_bound_claude", fixture := "testdata/chain/E19/plant-raw-missing", target := "read:I.1:claude", key := "input_missing:evidence/reads/gates/claude/I.1.answer.md" },
    { check := "reads_bound_claude", fixture := "testdata/chain/E19/plant-raw-empty", target := "read:I.1:claude", key := "input_empty:evidence/reads/gates/claude/I.1.answer.md" },
    { check := "reads_bound_claude", fixture := "testdata/chain/E19/plant-raw-unreadable", target := "read:I.1:claude", key := "input_unreadable:evidence/reads/gates/claude/I.1.answer.md" }
  ]
  inputs := #["--evidence:reads", "--policy:AUTHORITY.toml", "--policy:READ-EXCEPTIONS.toml", "--at", "--release", "--heath", "units/units.json", "facts.json", "review/terms.toml", "docs/reports/overlaps.md", "Elements/BookI/PropNN.lean", "heath/I/NN.md", "book/I/NN.md", "mishnah/I/NN.md", "reading/I/NN.md", "review/I/NN.toml", "figures/I/NN.svg"]
  causes := allCauses
  cores := #[("unit_clear", .unit unitClearCore), ("reads_splits", .global splitsCore)]
}
end V1.Controls.E19

/-! ## Adapter -/
namespace V1.Controls.E19

def facts (ctx : V1.Chain.ChainCtx) (_ : V1.BookIUnit) : Facts :=
  { work := ctx.work, built := ctx.buildOk, buildTimedOut := ctx.buildTimedOut,
    factsOutcome := ctx.factsOutcome, freshFacts? := ctx.freshFacts? }

def checks : Array (String × V1.Chain.EdgeCheckFn) := #[
  ("reads_bound_claude", leanUnitAdapter (boundCore "claude") facts),
  ("read_gate_claude", leanUnitAdapter (gateCore "claude") facts),
  ("read_binding", leanUnitAdapter readBindingCore facts)
]
end V1.Controls.E19
