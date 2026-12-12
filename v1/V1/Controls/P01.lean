import V1.Controls.Core
import V1.Controls.Adapt
import Base.Regex

/-! Process capture helpers live here once (WAVE-RULES 2). Production never consults the workspace. -/
namespace V1.Controls.Process
open V1 V1.Chain Lean
abbrev CheckM := ExceptT Finding IO

def trim (s : String) : String := s.trimAscii.toString
def takeStr (s : String) (n : Nat) : String := String.ofList (s.toList.take n)
def sha (s : String) : String := Base.Sha256.digest s.toUTF8
def hex (s : String) (n : Nat := 64) : Bool := s.length == n && s.toList.all (fun c => c.isDigit || ('a' ≤ c && c ≤ 'f'))
def anchor (s : String) : String := if (anchorForm? s).isSome && !(s.contains ':') then s else hashAnchor s
def finding (cause id msg : String) : Finding := ⟨mkKey cause [anchor id], msg⟩
-- Encode an individual source identity that the owning control's key grammar reserves.
def anchorFor (owner id : String) : String := if id == owner then hashAnchor id else anchor id
def findingFor (owner cause id msg : String) : Finding := ⟨mkKey cause [anchorFor owner id], msg⟩
def malformed (p msg : String) : Finding := inputMalformed p s!"{p}: {msg}"
def liftE (e : Except Finding α) : CheckM α := ExceptT.mk (pure e)
def require (b : Bool) (p msg : String) : CheckM Unit := if b then pure () else throw (malformed p msg)
def safeRel (s : String) : Bool := !s.isEmpty && !(System.FilePath.mk s).isAbsolute &&
  !(s.contains '\\') && (s.splitOn "/").all (fun x => !x.isEmpty && x != "." && x != "..")

private def readOutside (root : Option System.FilePath) (flag label rel : String) : IO (Except Finding String) := do
  let some root := root | return .error (inputMissing flag s!"missing {flag}")
  let a := label ++ "/" ++ rel
  if !safeRel rel then return .error (malformed a "noncanonical path")
  try
    -- The root is resolved once (as `Core.readOutside` and `A13.readAt` do), so a clean root reached through a
    -- symlinked ancestor such as `/tmp` is read; every component below it is still refused if it is a symlink
    -- (S5 wave 2, P01 F3).
    let realRoot ← IO.FS.realPath root
    if (← realRoot.symlinkMetadata).type != .dir then
      return .error (inputUnreadable a s!"{a}: input root is not a directory")
    let mut p := realRoot
    for c in rel.splitOn "/" do
      p := p / c
      let m ← p.symlinkMetadata
      if m.type == .symlink then return .error (inputUnreadable a s!"{a}: symlink")
    let m ← p.metadata
    if m.type != .file then return .error (inputUnreadable a s!"{a}: not a regular file")
    match ← readUtf8File p with
    | .error _ => return .error (inputUnreadable a s!"{a}: unreadable UTF-8")
    | .ok s => if s.isEmpty then return .error (inputEmpty a s!"{a}: empty input") else return .ok s
  catch e =>
    match e with
    | .noFileOrDirectory .. => return .error (inputMissing a s!"missing {a}")
    | _ => return .error (inputUnreadable a s!"{a}: unreadable input")

private partial def walkPacket (root : System.FilePath) (sub : String) : IO (Except Finding (Array String)) := do
  let a := "evidence/" ++ sub
  try
    let m ← (root / sub).symlinkMetadata
    if m.type == .symlink || (m.type != .file && m.type != .dir) then
      return .error (inputUnreadable a s!"{a}: symlink or special input")
    if m.type == .file then return .ok #[a]
    let mut out := #[]
    for e in ← (root / sub).readDir do
      match ← walkPacket root (sub ++ "/" ++ e.fileName) with
      | .error f => return .error f
      | .ok xs => out := out ++ xs
    return .ok (out.qsort (· < ·))
  catch e =>
    match e with
    | .noFileOrDirectory .. => return .error (inputMissing a s!"missing {a}")
    | _ => return .error (inputUnreadable a s!"{a}: unreadable directory")

def packet (inp : CoreIn) (p f : String) : CheckM String := ExceptT.mk (readEvidence inp s!"process/{p}/{f}")
def jsonRows (a txt : String) : CheckM (Array Json) := liftE (parseJsonLines a txt)
def rows (inp : CoreIn) (p f : String) : CheckM (Array Json) := do
  jsonRows s!"evidence/process/{p}/{f}" (← packet inp p f)
def object (a txt : String) : CheckM Json := do
  let j ← liftE ((Json.parse txt).mapError (fun _ => malformed a "invalid JSON"))
  match j with | .obj _ => pure j | _ => throw (malformed a "expected object")
def field (a : String) (j : Json) (k : String) : CheckM String :=
  liftE ((j.getObjValAs? String k).mapError (fun _ => malformed a s!"missing/string field {k}"))
def nonempty (a : String) (j : Json) (k : String) : CheckM String := do
  let s ← field a j k
  require (!(trim s).isEmpty) a s!"empty {k}"
  return s
def strings (a : String) (j : Json) (k : String) : CheckM (Array String) :=
  liftE ((j.getObjValAs? (Array String) k).mapError (fun _ => malformed a s!"string array {k}"))
def js (j : Json) (k : String) (d : String := "") : String := (j.getObjValAs? String k).toOption.getD d
def jv (j : Json) (k : String) : Json := (j.getObjVal? k).toOption.getD .null
def ja (j : Json) (k : String) : Array Json := (j.getObjValAs? (Array Json) k).toOption.getD #[]
def jb (j : Json) (k : String) : Bool := (j.getObjValAs? Bool k).toOption.getD false
def split (s : String) (sep : String := ",") : Array String := ((s.splitOn sep).map trim |>.filter (!·.isEmpty)).toArray

def observation (inp : CoreIn) (p f : String) : CheckM Observation := do
  liftE (readObservation s!"evidence/process/{p}/{f}" (← packet inp p f))

structure Table where
  header : Array String
  rows : Array (Array String)
  deriving Inhabited

def table (a txt : String) (required : Array String) (emptyOK : Bool := false) : CheckM Table := do
  let ls := txt.splitOn "\n"
  let ls := if ls.getLast! == "" then ls.dropLast else ls
  let h := ((ls.headD "").replace "\r" "").splitOn "\t" |>.toArray
  for r in required do require ((h.filter (· == r)).size == 1) a s!"expected one {r} column"
  require ((h.toList.eraseDups).length == h.size) a "duplicate columns"
  let mut out := #[]
  for l in ls.drop 1 do
    let cells := (l.replace "\r" "").splitOn "\t" |>.toArray
    require (cells.size == h.size) a "wrong field count"
    out := out.push cells
  if out.isEmpty && !emptyOK then throw (inputEmpty a s!"{a}: no rows")
  return ⟨h, out⟩
def cell (t : Table) (r : Array String) (k : String) : String :=
  ((t.header.zip r).find? (·.1 == k)).map (·.2) |>.getD ""
def tsv (inp : CoreIn) (p f : String) (h : Array String) (emptyOK : Bool := false) : CheckM Table := do
  table s!"evidence/process/{p}/{f}" (← packet inp p f) h emptyOK

def policy (inp : CoreIn) (p : String) (keys : Array String) : CheckM Base.Value := do
  let txt ← (ExceptT.mk (readPolicy inp "PROCESS.toml") : CheckM String)
  let doc ← liftE (parseTomlStrict "policy/PROCESS.toml" txt)
  let some v := valField? doc p | throw (malformed "policy/PROCESS.toml" s!"missing [{p}]")
  for k in keys do
    require ((valField? v k).isSome) "policy/PROCESS.toml" s!"missing {p}.{k}"
    let some r := valFieldStr? v (k ++ "_ruling") | throw (malformed "policy/PROCESS.toml" s!"missing ruling for {k}")
    require (!r.isEmpty) "policy/PROCESS.toml" "empty ruling"
  return v
def policyList (v : Base.Value) (k : String) : CheckM (Array String) := do
  let some xs := valField? v k >>= valList? | throw (malformed "policy/PROCESS.toml" s!"invalid {k}")
  let mut out := #[]
  for x in xs do
    let some s := valStr? x | throw (malformed "policy/PROCESS.toml" s!"invalid {k}")
    require (!s.isEmpty && !out.contains s) "policy/PROCESS.toml" s!"empty/duplicate {k}"
    out := out.push s
  require (!out.isEmpty) "policy/PROCESS.toml" s!"empty {k}"
  return out

def policyNat (v : Base.Value) (k : String) : CheckM Nat := do
  let some x := valField? v k | throw (malformed "policy/PROCESS.toml" s!"missing {k}")
  let s := match x with | .int n => toString n | _ => ""
  let some n := s.toNat? | throw (malformed "policy/PROCESS.toml" s!"nonnegative integer {k}")
  return n

def capture (inp : CoreIn) (p : String) (required : Array String) : CheckM Instant := do
  let a := s!"evidence/process/{p}/CAPTURE.toml"
  let d ← liftE (parseTomlStrict a (← packet inp p "CAPTURE.toml"))
  let some stamp := valFieldStr? d "captured_at" | throw (malformed a "missing captured_at")
  let some t := parseRfc3339 stamp | throw (malformed a "captured_at needs an offset")
  let some src := valField? d "source" >>= valList? | throw (malformed a "missing source manifest")
  let mut files := #[]
  for r in src do
    let some f := valFieldStr? r "file" | throw (malformed a "missing captured file")
    let some path := valFieldStr? r "path" | throw (malformed a "missing workspace source")
    let some h := valFieldStr? r "sha256" | throw (malformed a "missing source hash")
    require (safeRel f && safeRel path && hex h && !files.contains f) a "invalid/duplicate source"
    let bytes ← packet inp p f
    require (sha bytes == h) a s!"source hash differs: {f}"
    files := files.push f
  for f in required do require (files.contains f) a s!"source manifest omits {f}"
  let inventory ← (ExceptT.mk (listEvidence inp s!"process/{p}"))
  for path in inventory do
    let rel := String.ofList (path.toList.drop s!"evidence/process/{p}/".length)
    if rel != "CAPTURE.toml" && !rel.startsWith "checker/" then
      require (files.contains rel) a s!"source manifest omits captured file {rel}"
  return t

def evaluation (inp : CoreIn) (p : String) (cap : Instant) : CheckM Instant := do
  let some s := inp.at? | throw (inputMissing "--at" "missing --at")
  let some t := parseRfc3339 s | throw (malformed "--at" "invalid evaluation time")
  if !cap.le t then throw (finding "capture_time_mismatch" s!"evidence/process/{p}/CAPTURE.toml" "evaluation time precedes capture")
  return t

def late (now past : Instant) (minutes : Nat) : Bool :=
  !now.le { past with secs := past.secs + (minutes * 60 : Nat) }
def minuteAge (now past : Instant) : Nat := ((now.secs - past.secs).toNat + 30) / 60

def pad (n width : Nat) : String :=
  let s := toString n
  String.ofList (List.replicate (width-s.length) '0') ++ s

-- Inverse Gregorian civil-date conversion, independent of locale and the clock.
def civil (t : Instant) (offset : Int := 0) : Nat × Nat × Nat × Nat × Nat × Nat := Id.run do
  let secs := t.secs + offset
  let z := secs / 86400 + 719468
  let era := z / 146097
  let doe := z - era * 146097
  let yoe := (doe - doe/1460 + doe/36524 - doe/146096) / 365
  let y := yoe + era*400
  let doy := doe - (365*yoe + yoe/4 - yoe/100)
  let mp := (5*doy+2)/153
  let day := doy - (153*mp+2)/5 + 1
  let month := mp + (if mp < 10 then 3 else -9)
  let year := y + (if month <= 2 then 1 else 0)
  let rest := (secs % 86400).toNat
  return (year.toNat, month.toNat, day.toNat, rest/3600, rest/60%60, rest%60)

def utcMillis (t : Instant) : String :=
  let (y,m,d,h,mi,se) := civil t
  s!"{pad y 4}-{pad m 2}-{pad d 2}T{pad h 2}:{pad mi 2}:{pad se 2}.{pad (t.nanos*1000/10^t.fractionDigits) 3}Z"

private def hexWidth (n width : Nat) : String := Id.run do
  let digits := "0123456789abcdef".toList.toArray
  let mut value := n
  let mut out := []
  for _ in [:width] do
    out := digits[value % 16]! :: out
    value := value / 16
  return String.ofList out

def pyRepr (s : String) : String := Id.run do
  let quote := if s.contains '\'' && !s.contains '"' then '"' else '\''
  let mut out := String.singleton quote
  for c in s.toList do
    if c == quote || c == '\\' then out := out ++ "\\" ++ String.singleton c
    else if c == '\n' then out := out ++ "\\n"
    else if c == '\r' then out := out ++ "\\r"
    else if c == '\t' then out := out ++ "\\t"
    else if Base.Unicode.isprintable c.toNat then out := out ++ String.singleton c
    else if c.toNat <= 0xff then out := out ++ "\\x" ++ hexWidth c.toNat 2
    else if c.toNat <= 0xffff then out := out ++ "\\u" ++ hexWidth c.toNat 4
    else out := out ++ "\\U" ++ hexWidth c.toNat 8
  return out ++ String.singleton quote

def outcome (m : CheckM (Array Finding)) : IO CoreOut := do
  match ← m.run with | .ok fs => return .ofFindings fs | .error f => return .ofFindings #[f]

def checkerRoot : CheckM System.FilePath := do
  let some root ← checkerInstallRoot? | throw (inputMissing "checker/install" "installed checker root unavailable")
  return root

def checkerText (root : System.FilePath) (rel : String) : CheckM String :=
  ExceptT.mk (readOutside (some root) "checker/install" "checker" rel)

def fixtureChecker (inp : CoreIn) (p : String) : CheckM System.FilePath := do
  if inp.fixtureMode then
    let some e := inp.evidence? | throw (inputMissing "--evidence" "missing --evidence")
    return e / s!"process/{p}/checker"
  checkerRoot
end V1.Controls.Process

namespace V1.Controls.P01
open V1 V1.Chain V1.Controls Lean Process
private def anchor := Process.anchorFor "P01"
private def finding := Process.findingFor "P01"

structure State where
  rulings : Array Json
  commits : Array Json
  words : Array Json
  wmap : Table
  needed : Table
  cards : Array String
  criteria : Array String
  evidence : Table
  statuses : Array String
  kinds : Array String
  cache : Json
  asked : Json
  jevThreshold : JsonNumber
  masks : Array (Base.Regex.Pattern × String)
  reasons : Std.HashMap String String
  forbidden : Array Base.Regex.Pattern
  deriving Inhabited

/-- No object of `txt` repeats a key (the scan of `Core.parseJsonLines`, private there, kept here for P01's whole-file
    JSON packets): `Json.parse` keeps one of two equal keys, so a repeated key is refused, never collapsed (S5 wave 2,
    P01 advisory F2). -/
private def uniqueKeys (txt : String) : Bool := Id.run do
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
        let .ok value := Json.parse token | return false
        let .ok key := value.getStr? | return false
        let keys := stack.back!
        if keys.contains key then return false
        stack := stack.set! (stack.size - 1) (keys.push key)
    i := i + 1
  return true

private def uniqueObject (a txt : String) : CheckM Json := do
  require (uniqueKeys txt) a "duplicate JSON object key"
  object a txt

/-- A Jev answer as P01 reads it, from the cache or a collected `answers.jsonl` row: an object whose `choice` is a
    string or null and whose `probabilities` is null or an object of numbers in [0, 1]. Anything else is malformed,
    never a probability 0 that reads as "unknown" (S5 wave 2, P01 F1 and advisory F2). -/
private def jevAnswer (a : String) (answer : Base.Value) : CheckM Unit := do
  require ((valDict? answer).isSome) a "answer not an object"
  require (match valField? answer "choice" with | none | some .null | some (.str _) => true | _ => false) a
    "choice not a string"
  let probs := valField? answer "probabilities" |>.getD .null
  require (match probs with | .null | .dict _ => true | _ => false) a "probabilities not an object"
  for (_, prob) in (valDict? probs).getD #[] do
    require (match prob with
      | .int n => 0 ≤ n && n ≤ 1
      | .float x => 0.0 ≤ x && x ≤ 1.0
      | _ => false) a "probability not a number in [0, 1]"

def load (inp : CoreIn) : CheckM State := do
  let p := "p01"
  let files := #["rulings.jsonl", "COMMITMENTS.jsonl", "WORDS.jsonl", "WORDS-MAP.tsv", "CARDS-NEEDED.tsv", "CRITERIA.toml", "CARDS.tsv", "EVIDENCE-HASHES.tsv", "commit-jev-cache.json", "commit-jev-asked.json"]
  let _ ← capture inp p files
  let rulings ← rows inp p "rulings.jsonl"
  let commits ← rows inp p "COMMITMENTS.jsonl"
  let words ← rows inp p "WORDS.jsonl"
  let mut rulingIds := #[]
  for r in rulings do
    let id ← nonempty "evidence/process/p01/rulings.jsonl" r "id"
    require (!rulingIds.contains id) "evidence/process/p01/rulings.jsonl" "duplicate ruling identity"
    rulingIds := rulingIds.push id
    for k in #["id", "what_it_decides", "his_words_verbatim", "question_as_put"] do let _ ← field "evidence/process/p01/rulings.jsonl" r k
  for r in commits do
    let _ ← nonempty "evidence/process/p01/COMMITMENTS.jsonl" r "ruling"
    let _ ← nonempty "evidence/process/p01/COMMITMENTS.jsonl" r "status"
    for k in #["ruling", "status", "carrier", "proves", "evidence", "note"] do let _ ← field "evidence/process/p01/COMMITMENTS.jsonl" r k
  for r in words do
    let _ ← nonempty "evidence/process/p01/WORDS.jsonl" r "at"
    let _ ← field "evidence/process/p01/WORDS.jsonl" r "words"
  let wmap ← tsv inp p "WORDS-MAP.tsv" #["at", "words_hash", "rulings", "kind", "note"] true
  for row in wmap.rows do
    require (!(cell wmap row "at").isEmpty && hex (cell wmap row "words_hash")) "evidence/process/p01/WORDS-MAP.tsv" "invalid message identity"
  let needed ← tsv inp p "CARDS-NEEDED.tsv" #["ruling", "proves"] true
  -- Identities are nonempty (and criteria unique): an empty one can neither be cited nor fail (S5 wave 2, P01
  -- advisory F2).
  for row in needed.rows do
    require (!(trim (cell needed row "ruling")).isEmpty) "evidence/process/p01/CARDS-NEEDED.tsv" "empty ruling identity"
  let cardsT ← tsv inp p "CARDS.tsv" #["card"] true
  let mut cards := cardsT.rows.map (cell cardsT · "card")
  for card in cards do
    require (!(trim card).isEmpty) "evidence/process/p01/CARDS.tsv" "empty card identity"
  if let some e := inp.evidence? then
    if ← (e / "process/p01/CARDS.jsonl").pathExists then
      for row in ← rows inp p "CARDS.jsonl" do
        cards := cards.push (← nonempty "evidence/process/p01/CARDS.jsonl" row "card")
  let c ← liftE ((parseTomlStr (← packet inp p "CRITERIA.toml")).mapError (fun _ => malformed "evidence/process/p01/CRITERIA.toml" "invalid TOML"))
  let some cs := valField? c "criterion" >>= valList? | throw (malformed "evidence/process/p01/CRITERIA.toml" "missing criterion")
  let mut criteria := #[]
  for c in cs do
    let some id := valFieldStr? c "id" | throw (malformed "evidence/process/p01/CRITERIA.toml" "criterion id")
    require (!(trim id).isEmpty && !criteria.contains id) "evidence/process/p01/CRITERIA.toml" "empty/duplicate criterion identity"
    criteria := criteria.push id
  require (!criteria.isEmpty) "evidence/process/p01/CRITERIA.toml" "empty criteria"
  let evidence ← tsv inp p "EVIDENCE-HASHES.tsv" #["path", "state", "sha256"] true
  let mut observedPaths := #[]
  for r in evidence.rows do
    let path := cell evidence r "path"
    require (!path.isEmpty && !observedPaths.contains path) "evidence/process/p01/EVIDENCE-HASHES.tsv" "empty/duplicate observed path"
    observedPaths := observedPaths.push path
    require (#["file", "missing", "refused"].contains (cell evidence r "state")) "evidence/process/p01/EVIDENCE-HASHES.tsv" "invalid state"
    require (cell evidence r "state" != "file" || hex (cell evidence r "sha256")) "evidence/process/p01/EVIDENCE-HASHES.tsv" "invalid SHA-256"
    if (Base.Regex.search (Base.Regex.const "#L[0-9]+-L[0-9]+$") (Base.str path)).isSome && cell evidence r "state" == "file" then
      require (hex (cell evidence r "full_sha256")) "evidence/process/p01/EVIDENCE-HASHES.tsv" "ranged evidence requires full_sha256 for Jev's key"
  let pol ← policy inp p #["statuses", "kinds", "jev_probability", "mask_patterns", "mask_replacements", "forbidden_path_patterns"]
  let statuses ← policyList pol "statuses"
  let kinds ← policyList pol "kinds"
  let forbiddenText ← policyList pol "forbidden_path_patterns"
  let mut forbidden := #[]
  for pattern in forbiddenText do
    forbidden := forbidden.push (← liftE ((Base.Regex.compile (Base.str pattern)).mapError (fun _ => malformed "policy/PROCESS.toml" "invalid forbidden path pattern")))
  let some prob := valField? pol "jev_probability" | throw (malformed "policy/PROCESS.toml" "missing Jev probability")
  let probText := match prob with | .float n => Base.Floats.repr n true | .int n => toString n | _ => ""
  let threshold ← liftE (((Json.parse probText).bind (·.getNum?)).mapError (fun _ => malformed "policy/PROCESS.toml" "invalid Jev probability"))
  require (!JsonNumber.lt threshold 0 && !JsonNumber.lt 1 threshold) "policy/PROCESS.toml" "probability outside [0,1]"
  let some pats := valField? pol "mask_patterns" >>= valList? | throw (malformed "policy/PROCESS.toml" "mask_patterns required")
  let some reps := valField? pol "mask_replacements" >>= valList? | throw (malformed "policy/PROCESS.toml" "mask_replacements required")
  require (pats.size == reps.size) "policy/PROCESS.toml" "mask lists differ in length"
  let mut masks := #[]
  for (pat, rep) in pats.zip reps do
    let some pat := valStr? pat | throw (malformed "policy/PROCESS.toml" "mask pattern string required")
    let some rep := valStr? rep | throw (malformed "policy/PROCESS.toml" "mask replacement string required")
    let rx ← liftE ((Base.Regex.compile (Base.str pat)).mapError (fun _ => malformed "policy/PROCESS.toml" "invalid mask regex"))
    masks := masks.push (rx, rep)
  let cacheText ← packet inp p "commit-jev-cache.json"
  let mut cache ← uniqueObject "evidence/process/p01/commit-jev-cache.json" cacheText
  let rawCache ← liftE ((Base.Json.loads (Base.str cacheText)).mapError (fun _ => malformed "evidence/process/p01/commit-jev-cache.json" "invalid cache"))
  let mut reasons : Std.HashMap String String := {}
  for (key, value) in (valDict? rawCache).getD #[] do
    jevAnswer "evidence/process/p01/commit-jev-cache.json" value
    let choice := (valFieldStr? value "choice").getD "None"
    let probs := valField? value "probabilities" |>.getD .null
    reasons := reasons.insert key s!"Jev: {choice} (p={Base.text (Base.Json.dump probs)})"
  let asked ← uniqueObject "evidence/process/p01/commit-jev-asked.json" (← packet inp p "commit-jev-asked.json")
  match asked with
  | .obj object =>
    for (qid, entry) in object.toArray do
      match entry with | .obj _ => pure () | _ => throw (malformed "evidence/process/p01/commit-jev-asked.json" "asked entry not an object")
      -- A question names its cache key: an empty or non-string one cannot bind a collected answer (advisory F2).
      require (!(trim qid).isEmpty) "evidence/process/p01/commit-jev-asked.json" "empty question identity"
      let _ ← nonempty "evidence/process/p01/commit-jev-asked.json" entry "key"
  | _ => pure ()
  if let some e := inp.evidence? then
    -- The collected-answer folder, if present, is a real folder: a regular file, a symlink or a special file there is
    -- refused (`input_unreadable`), never read through or left to throw (S5 wave 2, P01 F1).
    let outAnchor := "evidence/process/p01/jev/out"
    let entries? : Option (Array IO.FS.DirEntry) ← ExceptT.mk (do
      try
        let dir := (← IO.FS.realPath e) / "process/p01/jev/out"
        let md? : Option IO.FS.Metadata ← try pure (some (← dir.symlinkMetadata)) catch err =>
          match err with | .noFileOrDirectory .. => pure none | _ => throw err
        match md? with
        | none => return .ok none
        | some m =>
          if m.type != .dir then return .error (inputUnreadable outAnchor s!"{outAnchor}: not a directory")
          return .ok (some ((← dir.readDir).qsort (fun a b => a.fileName < b.fileName)))
      catch _ => return .error (inputUnreadable outAnchor s!"{outAnchor}: unreadable directory"))
    if let some entries := entries? then
      for entry in entries do
        require (entry.fileName.startsWith "commit-") outAnchor "unexpected Jev cache directory"
        let answerPath := s!"jev/out/{entry.fileName}/answers.jsonl"
        let ansAnchor := s!"evidence/process/p01/{answerPath}"
        let text ← packet inp p answerPath
        let _ ← jsonRows ansAnchor text
        for line in text.splitOn "\n" do
          if line.isEmpty then continue
          let a ← object ansAnchor line
          -- Every collected row is checked, used or not: a null answer is "no answer yet", anything else is an answer.
          let raw ← liftE ((Base.Json.loads (Base.str line)).mapError (fun _ => malformed ansAnchor "invalid answer"))
          let answer := valField? raw "answer" |>.getD .null
          match answer with
          | .null => pure ()
          | _ => jevAnswer ansAnchor answer
          let key := js (jv asked (js a "id")) "key"
          if !key.isEmpty && (cache.getObjVal? key).toOption.isNone then
            match jv a "answer" with
            | .obj _ =>
              cache := cache.setObjVal! key ((jv a "answer").setObjVal! "at" (jv a "at"))
              let choice := valFieldStr? answer "choice" |>.getD "None"
              let probabilities := valField? answer "probabilities" |>.getD .null
              reasons := reasons.insert key s!"Jev: {choice} (p={Base.text (Base.Json.dump probabilities)})"
            | _ => pure ()
  return { rulings, commits, words, wmap, needed, cards, criteria, evidence, statuses, kinds, cache, asked, jevThreshold := threshold, masks, reasons, forbidden }

private def badRefs (s : String) (ids : Array String) (commands : Bool := false) : Array String :=
  let xs := split s
  -- A command reference names a command: a bare `cmd:` proves nothing (S5 wave 2, P01 advisory F1).
  if xs.isEmpty then #["(none)"] else xs.filter (fun x => !ids.contains x &&
    !(commands && x.startsWith "cmd:" && !(trim (String.ofList (x.toList.drop 4))).isEmpty))

def latestRows (rows : Array Json) : Array Json := Id.run do
  let mut out := #[]
  for r in rows do
    match out.findIdx? (js · "ruling" == js r "ruling") with
    | none => out := out.push r
    | some i => out := out.set! i r
  return out
private def msgSubject (r : Json) : String := s!"message {js r "at"} {takeStr (sha (js r "words")) 8}"
private def msgAnchor (r : Json) : String := hashAnchor (js r "at" ++ "|" ++ sha (js r "words"))

private def evidenceRef (ev : String) : Option (String × String × String) := do
  let m ← Base.Regex.fullmatch (Base.Regex.const "(.+?)(?:#L[0-9]+-L[0-9]+)?@([0-9a-f]{16})") (Base.str ev)
  let path ← (m.caps[0]?).bind (fun x => x)
  let hash ← (m.caps[1]?).bind (fun x => x)
  return (Base.text path, takeStr ev (ev.length - 17), Base.text hash)

private def refused (s : State) (path : String) : Bool :=
  let parts := path.splitOn "/"
  let canonical := String.intercalate "/" (parts.filter (fun p => !p.isEmpty && p != "."))
  (System.FilePath.mk path).isAbsolute || parts.contains ".." ||
    s.forbidden.any (fun rx => (Base.Regex.search rx (Base.str canonical)).isSome)

private def privateFree (s : State) (text : String) : String :=
  s.masks.foldl (fun t (rx, rep) => Base.text (Base.Regex.subText rx (Base.str t) rep)) text

structure JevResult where
  subject : String
  idAnchor : String
  isMessage : Bool
  status : String
  verdict : String
  why : String
  deriving Inhabited

private def pythonNumber (n : JsonNumber) : Float :=
  Base.Floats.fromDecimal (decide (n.mantissa < 0)) n.mantissa.natAbs (-(Int.ofNat n.exponent))

private def fromCache (s : State) (subject idAnchor status key qid : String) (message : Bool) : JevResult := Id.run do
  let ans := (s.cache.getObjVal? key).toOption
  let mut verdict := "unknown"
  let why := match ans with
    | none => if (s.asked.getObjVal? qid).isOk then "asked, no answer yet" else "not asked"
    | some a => s.reasons[key]?.getD s!"Jev: {js a "choice" "None"} (p={(jv a "probabilities").compress})"
  if let some a := ans then
    let choice := js a "choice"
    let prob := ((jv a "probabilities").getObjVal? choice).toOption.bind (fun p => p.getNum?.toOption)
    if (choice == "yes" || choice == "no") && pythonNumber (prob.getD 0) >= pythonNumber s.jevThreshold then
      verdict := if (choice == "yes") == message then "red" else "green"
  return { subject, idAnchor, isMessage := message, status, verdict, why }

def jevResults (s : State) : Array JevResult := Id.run do
  let mut results := #[]
  for r in latestRows s.commits do
    let id := js r "ruling"
    let st := js r "status"
    if !(#["DONE", "NO-WORK", "OLD-LINE"].contains st) then continue
    let some ruling := s.rulings.find? (js · "id" == id) | continue
    let his := js ruling "his_words_verbatim"
    let question := js ruling "question_as_put"
    let words := privateFree s (js ruling "what_it_decides" ++ (if his.isEmpty then "" else s!" (his words: \"{his}\")") ++ (if question.isEmpty then "" else s!" (asked: {question})"))
    let note := Base.text (Base.Regex.subText (Base.Regex.const "\\s*\\|\\s*captain .*$") (Base.str (js r "note")) "")
    let mut evidenceHashes := ""
    let mut valid := true
    let mut haveEvidence := false
    if st == "DONE" then
      for ev in split (js r "evidence") ";" do
        let some (path, ref, _) := evidenceRef ev | valid := false; continue
        if refused s path then valid := false; continue
        let row := s.evidence.rows.find? (cell s.evidence · "path" == ref)
        match row with
        | none => valid := false
        | some row =>
          if cell s.evidence row "state" == "refused" then valid := false
          if cell s.evidence row "state" == "file" then
            haveEvidence := true
            let full := cell s.evidence row "full_sha256"
            let full := if full.isEmpty then cell s.evidence row "sha256" else full
            let rangeTag := if ref == path then "" else ":" ++ ((String.ofList (ref.toList.drop (path.length+2))).replace "-L" "-")
            evidenceHashes := evidenceHashes ++ full ++ rangeTag
    if st == "DONE" && (!valid || !haveEvidence) then continue
    let key := sha words ++ ":" ++ sha (if st == "DONE" then evidenceHashes else st ++ privateFree s note)
    results := results.push (fromCache s id (anchor id) st key ("cm-" ++ takeStr (sha key) 20) false)
  for w in s.words do
    let wh := sha (js w "words")
    let row := s.wmap.rows.reverse.find? (fun r => cell s.wmap r "at" == js w "at" && cell s.wmap r "words_hash" == wh)
    if row.any (fun r => let refs := split (cell s.wmap r "rulings"); refs.isEmpty || refs == #["NONE"]) then
      results := results.push (fromCache s (msgSubject w) (msgAnchor w) "MESSAGE" ("w:" ++ wh) ("cw-" ++ takeStr wh 20) true)
  return results

def judge (s : State) : Array Finding := Id.run do
  let mut fs := #[]
  let ids := s.rulings.map (js · "id")
  for w in s.words do
    let stamp := js w "at"
    let wh := sha (js w "words")
    let row := s.wmap.rows.reverse.find? (fun r => cell s.wmap r "at" == stamp && cell s.wmap r "words_hash" == wh)
    let subj := msgSubject w
    let a := msgAnchor w
    match row with
    | none => fs := fs.push ⟨mkKey "message_unmapped" [a], s!"FAIL {subj}: no row in WORDS-MAP.tsv"⟩
    | some r =>
      let refs := split (cell s.wmap r "rulings")
      if refs.isEmpty || refs == #["NONE"] then
        if !s.kinds.contains (cell s.wmap r "kind") then
          fs := fs.push ⟨mkKey "message_kind" [a], s!"FAIL {subj}: NONE with no kind of {String.intercalate "/" s.kinds.toList}"⟩
      else
        let bad := refs.filter (!ids.contains ·)
        if !bad.isEmpty then fs := fs.push ⟨mkKey "message_ruling_unknown" [a], s!"FAIL {subj}: ruling not in RULINGS.tsv: {String.intercalate ", " bad.toList}"⟩
  for id in ids do
    if !s.commits.any (js · "ruling" == id) then fs := fs.push (finding "no_row" id s!"FAIL {id}: no row in COMMITMENTS.tsv")
  let mut seen := #[]
  for r in s.commits do
    let id := js r "ruling"
    if seen.contains id then fs := fs.push (finding "two_rows" id s!"FAIL {id}: two rows")
    seen := seen.push id
  for r in latestRows s.commits do
    let id := js r "ruling"
    let add := fun cause msg => finding cause id s!"FAIL {id}: {msg}"
    if !ids.contains id then fs := fs.push (add "unknown_ruling" "no such ruling in RULINGS.tsv")
    let st := js r "status"
    if !s.statuses.contains st then fs := fs.push (add "bad_status" s!"status {pyRepr st} is not one of {String.intercalate ", " s.statuses.toList}")
    else if st == "OPEN" then fs := fs.push (add "open" "OPEN: not carried (CARDS-NEEDED.tsv)")
    else if st == "CRITERION" || st == "CARD" then
      let bad := badRefs (js r "carrier") (if st == "CARD" then s.cards else s.criteria)
      if !bad.isEmpty then fs := fs.push (add (if st == "CARD" then "card_unknown" else "criterion_unknown") s!"{if st == "CARD" then "card not in CARDS.tsv" else "criterion not in CRITERIA.toml"}: {String.intercalate ", " bad.toList}")
      if st == "CARD" then
        let bad := badRefs (js r "proves") s.criteria true
        if !bad.isEmpty then fs := fs.push (add "card_unproved" s!"CARD with no code to prove it delivered (proves): {String.intercalate ", " bad.toList}")
    else if st == "DONE" then
      let evs := split (js r "evidence") ";"
      let valid := evs.all (fun e => (evidenceRef e).isSome)
      if evs.isEmpty || !valid then fs := fs.push (add "done_no_evidence" "DONE with no evidence path@sha16[;...]")
      else if evs.any (fun e => (evidenceRef e).any (fun (path, named, _) =>
          refused s path || (s.evidence.rows.find? (cell s.evidence · "path" == named)).any (cell s.evidence · "state" == "refused"))) then
        fs := fs.push (add "done_refused_path" "DONE with a refused evidence path (outside the workspace or forbidden)")
      else
        for ev in evs do
          let (path, named, expected) := (evidenceRef ev).getD ("", "", "")
          let row := s.evidence.rows.find? (fun x => cell s.evidence x "path" == named)
          match row with
          | none => fs := fs.push (inputMissing "evidence/process/p01/EVIDENCE-HASHES.tsv" s!"missing captured evidence observation for {path}")
          | some row =>
            let state := cell s.evidence row "state"
            if state == "refused" then fs := fs.push (add "done_refused_path" "DONE with a refused evidence path (outside the workspace or forbidden)")
            else if state == "missing" then fs := fs.push (add "evidence_missing" s!"evidence missing: {path}")
            else if takeStr (cell s.evidence row "sha256") 16 != expected then
              fs := fs.push (add "evidence_changed" s!"evidence changed since it was recorded: {path} (now {takeStr (cell s.evidence row "sha256") 16})")
    else if st == "NO-WORK" || st == "OLD-LINE" then
      if (trim (js r "note")).isEmpty then fs := fs.push (add "note_missing" s!"{st} with no note saying why")
    else if st != "SUPERSEDED" then
      fs := fs.push (add "bad_status" s!"status '{st}' has no implemented placement rule")
  -- A supersession whose chain ends at a row Jev fails ends at an unplaced ruling too. Jev's findings are pushed last
  -- (their order is the legacy report's), so their anchors are taken here first (S5 wave 2, P01 F2).
  let jevRed := ((jevResults s).filter (fun r => r.verdict == "red" && !r.isMessage)).map (·.idAnchor)
  for r in latestRows s.commits do
    if js r "status" != "SUPERSEDED" then continue
    let id := js r "ruling"
    let mut cur := trim (js r "carrier")
    let mut chainSeen := #[id]
    for _ in [:s.commits.size + 1] do
      match (latestRows s.commits).find? (js · "ruling" == cur) with
      | none =>
        fs := fs.push (finding "superseded_unplaced" id s!"FAIL {id}: superseded by {if cur.isEmpty then "(none)" else cur}, which has no row")
        break
      | some next =>
        if chainSeen.contains cur then
          fs := fs.push (finding "superseded_cycle" id s!"FAIL {id}: a cycle of supersessions")
          break
        chainSeen := chainSeen.push cur
        if js next "status" != "SUPERSEDED" then
          if fs.any (fun f => f.key.endsWith (":" ++ anchor cur)) || jevRed.contains (anchor cur) then
            fs := fs.push (finding "superseded_unplaced" id s!"FAIL {id}: superseded by {cur}, which is not placed")
          break
        cur := trim (js next "carrier")
  for r in s.needed.rows do
    let bad := badRefs (cell s.needed r "proves") s.criteria true
    let id := cell s.needed r "ruling"
    if !bad.isEmpty then fs := fs.push (finding "needed_unproved" id s!"FAIL CARDS-NEEDED {id}: proposed card with no code to prove it (proves): {String.intercalate ", " bad.toList}")
  for r in jevResults s do
    if r.verdict == "red" then
      fs := fs.push ⟨mkKey (if r.isMessage then "message_missed" else "jev_red") [r.idAnchor],
        if r.isMessage then s!"FAIL {r.subject}: Jev: this message gives a decision to act on, and no ruling cites it ({r.why})"
        else s!"FAIL {r.subject}: Jev says the {r.status} row fails the ruling: {r.why}"⟩
  return fs

def core (inp : CoreIn) : IO CoreOut := outcome do return judge (← load inp)

private def groupedFailures (fs : Array Finding) : Array String := Id.run do
  let mut groups : Array (String × Array String) := #[]
  for f in fs do
    let parts := f.msg.splitOn ": "
    let subject := parts.headD f.msg
    let detail := String.intercalate ": " parts.tail
    match groups.findIdx? (·.1 == subject) with
    | none => groups := groups.push (subject, #[detail])
    | some i => groups := groups.set! i (subject, groups[i]!.2.push detail)
  let rank := fun (subject : String) =>
    let id := (subject.splitOn " ").getLast!
    if subject.startsWith "FAIL message " then (0, 0)
    else if subject.startsWith "FAIL CARDS-NEEDED " then (8, 0)
    else if id.startsWith "E" then (1, (String.ofList (id.toList.drop 1)).toNat?.getD 0)
    else if id.startsWith "R" then (2, (String.ofList (id.toList.drop 1)).toNat?.getD 0)
    else (9, 0)
  let ordered := groups.zipIdx |>.qsort (fun (a,i) (b,j) =>
    let ar := rank a.1; let br := rank b.1
    if ar.1 != br.1 then ar.1 < br.1
    else if ar.2 != br.2 then ar.2 < br.2
    else if ar.1 == 0 then a.1 < b.1 else i < j)
  return ordered.map (fun ((s,ds),_) => s ++ ": " ++ String.intercalate "; " ds.toList)

def summaries (s : State) (out : CoreOut) : Array String := Id.run do
  let results := jevResults s
  let msgs := results.filter (·.isMessage)
  let rs := results.filter (!·.isMessage)
  let count := fun (xs : Array JevResult) v => (xs.filter (·.verdict == v)).size
  let noRows := (out.findings.filter (fun f => keyCause f.key == "message_unmapped")).size
  let noneRows := (s.wmap.rows.filter (fun r => let refs := split (cell s.wmap r "rulings"); refs.isEmpty || refs == #["NONE"])).size
  let ids := s.rulings.map (js · "id")
  let failedIds := (out.findings.filter (fun f => !(keyCause f.key).startsWith "message_" && keyCause f.key != "needed_unproved")).map (fun f => (f.key.splitOn ":").getLast!) |>.toList.eraseDups.toArray
  let nOpen := (s.commits.filter (fun r => js r "status" == "OPEN" && ids.contains (js r "ruling"))).size
  let badRulings := (ids.filter (fun id => failedIds.contains (anchor id))).size
  let msgIds := (out.findings.filter (fun f => (keyCause f.key).startsWith "message_")).map (·.key.splitOn ":" |>.getLast!) |>.toList.eraseDups.length
  let wordsNote := if msgIds == 0 then "" else s!"; {msgIds} owner message(s) failing, {noRows} of them unmapped (record.py map)"
  let cards := s.commits.filter (js · "status" == "CARD")
  let badCards := (out.findings.filter (fun f => keyCause f.key == "card_unproved")).size
  let badNeeded := (out.findings.filter (fun f => keyCause f.key == "needed_unproved")).size
  return #[
    s!"link 1 messages: {s.words.size} messages, {s.wmap.rows.size-noneRows} mapped to rulings, {noneRows} NONE; missing rows {noRows}; Jev on NONE: {count msgs "green"} green, {count msgs "red"} red (missed decisions; {count msgs "red"} drafted now), {count msgs "unknown"} unknown",
    s!"commitments: {s.rulings.size} rulings, {s.rulings.size-badRulings} placed, {nOpen} open, {badRulings-nOpen} broken" ++ wordsNote,
    s!"link 2 by status: {String.intercalate ", " (s.statuses.map (fun st => s!"{st} {(s.commits.filter (js · "status" == st)).size}")).toList}; Jev on DONE/NO-WORK/OLD-LINE: {count rs "green"} green, {count rs "red"} red, {count rs "unknown"} unknown",
    s!"link 3 cards: {cards.size} CARD rows, {cards.size-badCards} with a proving criterion; {s.needed.rows.size} proposed cards, {s.needed.rows.size-badNeeded} with one"]

def legacySummary (inp : CoreIn) (out : CoreOut) : IO String := do
  match ← (load inp).run with | .ok s => return (summaries s out)[1]! | .error _ => return "commitments: FAIL input error"

def legacyLines (inp : CoreIn) (out : CoreOut) : IO (Array String) := do
  match ← (load inp).run with
  | .error _ => return out.findings.map (·.msg)
  | .ok s =>
    let mut ls := groupedFailures out.findings
    for r in (jevResults s).qsort (fun a b => a.subject < b.subject) do
      if r.verdict == "unknown" then
        let note := (s.commits.find? (js · "ruling" == r.subject)).map (js · "note") |>.getD ""
        let matched := Base.Regex.search (Base.Regex.const "captain \\d\\d:\\d\\d[^|]*") (Base.str note)
        let judged := matched.map (fun (i,m) => " [" ++ takeStr (Base.text ((Base.str note).extract i m.pos)) 80 ++ "]") |>.getD ""
        ls := ls.push s!"UNKNOWN {r.subject}: {r.why}{judged}"
    return ls ++ summaries s out

/-! ## Adapter -/
def control : Control := {
  id := "P01", family := "process", scope := "global", control := "Every owner ruling recorded and placed, every message mapped"
  redWhen := "open or broken", upstream := "-", release := "all"
  edges := #[{ id := "commitments", fromPats := #["process", "policy"], toPat := "process-ok", check := "commitments", status := .built, order := 1400 }]
  routes := #[{ check := "commitments", clean := "testdata/chain/P01/clean", plant := "testdata/chain/P01/plant-open", target := "process-ok", key := "open:R901" }]
  plants := #[
    { check := "commitments", fixture := "testdata/chain/P01/plant-bad_status", target := "process-ok", key := "bad_status:R901" },
    { check := "commitments", fixture := "testdata/chain/P01/plant-card_unknown", target := "process-ok", key := "card_unknown:R901" },
    { check := "commitments", fixture := "testdata/chain/P01/plant-card_unproved", target := "process-ok", key := "card_unproved:R901" },
    { check := "commitments", fixture := "testdata/chain/P01/plant-criterion_unknown", target := "process-ok", key := "criterion_unknown:R901" },
    { check := "commitments", fixture := "testdata/chain/P01/plant-done_no_evidence", target := "process-ok", key := "done_no_evidence:R902" },
    { check := "commitments", fixture := "testdata/chain/P01/plant-done_refused_path", target := "process-ok", key := "done_refused_path:R902" },
    { check := "commitments", fixture := "testdata/chain/P01/plant-evidence_absent", target := "process-ok", key := "input_missing:--evidence" },
    { check := "commitments", fixture := "testdata/chain/P01/plant-evidence_changed", target := "process-ok", key := "evidence_changed:R902" },
    { check := "commitments", fixture := "testdata/chain/P01/plant-evidence_missing", target := "process-ok", key := "evidence_missing:R902" },
    { check := "commitments", fixture := "testdata/chain/P01/plant-input_empty", target := "process-ok", key := "input_empty:evidence/process/p01/WORDS.jsonl" },
    { check := "commitments", fixture := "testdata/chain/P01/plant-input_malformed", target := "process-ok", key := "input_malformed:evidence/process/p01/WORDS.jsonl" },
    { check := "commitments", fixture := "testdata/chain/P01/plant-input_missing", target := "process-ok", key := "input_missing:evidence/process/p01/WORDS.jsonl" },
    { check := "commitments", fixture := "testdata/chain/P01/plant-input_unreadable", target := "process-ok", key := "input_unreadable:evidence/process/p01/WORDS.jsonl" },
    { check := "commitments", fixture := "testdata/chain/P01/plant-jev_red", target := "process-ok", key := "jev_red:R902" },
    { check := "commitments", fixture := "testdata/chain/P01/plant-message_kind", target := "process-ok", key := "message_kind:h715abe359b95" },
    { check := "commitments", fixture := "testdata/chain/P01/plant-message_missed", target := "process-ok", key := "message_missed:h715abe359b95" },
    { check := "commitments", fixture := "testdata/chain/P01/plant-message_ruling_unknown", target := "process-ok", key := "message_ruling_unknown:h8f70b78186b9" },
    { check := "commitments", fixture := "testdata/chain/P01/plant-message_unmapped", target := "process-ok", key := "message_unmapped:h115eda155af0" },
    { check := "commitments", fixture := "testdata/chain/P01/plant-needed_unproved", target := "process-ok", key := "needed_unproved:R901" },
    { check := "commitments", fixture := "testdata/chain/P01/plant-no_row", target := "process-ok", key := "no_row:R901" },
    { check := "commitments", fixture := "testdata/chain/P01/plant-note_missing", target := "process-ok", key := "note_missing:R901" },
    { check := "commitments", fixture := "testdata/chain/P01/plant-policy_missing", target := "process-ok", key := "input_missing:policy/PROCESS.toml" },
    { check := "commitments", fixture := "testdata/chain/P01/plant-reordered", target := "process-ok", key := "open:R901" },
    { check := "commitments", fixture := "testdata/chain/P01/plant-superseded_cycle", target := "process-ok", key := "superseded_cycle:R903" },
    { check := "commitments", fixture := "testdata/chain/P01/plant-superseded_unplaced", target := "process-ok", key := "superseded_unplaced:R903" },
    { check := "commitments", fixture := "testdata/chain/P01/plant-two_rows", target := "process-ok", key := "two_rows:R901" },
    { check := "commitments", fixture := "testdata/chain/P01/plant-unknown_ruling", target := "process-ok", key := "unknown_ruling:R999" },
    { check := "commitments", fixture := "testdata/chain/P01/plant-jev_collected", target := "process-ok", key := "jev_red:R902" },
    { check := "commitments", fixture := "testdata/chain/P01/plant-message_unmapped-reordered", target := "process-ok", key := "message_unmapped:h115eda155af0" }
  ]
  inputs := #["--evidence:process/p01", "--policy:PROCESS.toml"]
  causes := #["message_unmapped", "message_kind", "message_ruling_unknown", "message_missed", "no_row", "two_rows", "unknown_ruling", "bad_status", "open", "criterion_unknown", "card_unknown", "card_unproved", "done_no_evidence", "done_refused_path", "evidence_missing", "evidence_changed", "note_missing", "superseded_unplaced", "superseded_cycle", "jev_red", "needed_unproved"]
  cores := #[("commitments", .global core)]
  legacySummary? := some legacySummary }

/-- Test runner only, below the adapter boundary; never called by a control.
    The frozen lakefile has no TestsW11 library target. Compile/run the standalone test source
    with the existing compiled library on LEAN_PATH, with a bounded process and propagated exit. -/
def runBatchTests (base : System.FilePath) : IO Nat := do
  let root ← IO.FS.realPath base
  let result ← runProcTimed "lean" #["--run", "TestsW11.lean"] (some root)
    #[("LEAN_PATH", some ((root / ".lake/build/lib/lean").toString))]
    (some (← resolveStepTimeoutMs "w11_tests" (some 120000)))
  IO.print result.stdout
  if !result.stderr.isEmpty then IO.eprint result.stderr
  if result.timedOut then IO.println "  FAIL w11.runner: timeout"
  return if result.exitCode == 0 && !result.timedOut then 0 else 1
end V1.Controls.P01
