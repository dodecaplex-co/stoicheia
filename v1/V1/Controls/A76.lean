import V1.Controls.Core
import V1.Controls.Adapt

namespace V1.Controls.A76
open V1 V1.Chain V1.Controls

/-- Batch-local input primitives. No candidate-local checker lookup, process or write. -/
def canonicalRel (s : String) : Bool :=
  !s.isEmpty && !s.startsWith "/" && !s.contains '\\' && !s.contains ':' &&
  !s.any (fun c => c.isWhitespace || c.toNat < 32 || c.toNat == 127) &&
  (s.splitOn "/").all (fun p => !p.isEmpty && p != "." && p != "..")

def canonicalId (s : String) : Bool :=
  !s.isEmpty && s.toList.head!.isAlphanum && s.toList.all (fun c =>
    c.toNat < 128 && (c.isAlphanum || c == '.' || c == '_' || c == '-'))

/-- Disambiguate an actual root filename from a unit/control/name anchor. This is its literal
    POSIX relative path (`./I.1`), not a hash or a rewrite of an emitted finding key. -/
def fileAnchor (path : String) : String :=
  if !path.contains '/' &&
      (path.startsWith "--" || (anchorForm? path).isNone || isUnitId path || #["E18", "A-53", "A-59", "A-76"].contains path) then
    "./" ++ path
  else path

private def regularAncestors (root : System.FilePath) (anchor : String) : IO (Except Finding Unit) := do
  try
    let mut cursor? := some root
    while let some cursor := cursor? do
      if (← cursor.symlinkMetadata).type != .dir then
        return .error (inputUnreadable anchor "input path contains a symlink/non-directory ancestor")
      let parent? := cursor.parent
      if parent? == some cursor then break
      cursor? := parent?
    return .ok ()
  catch _ => return .error (inputUnreadable anchor "cannot inspect input path ancestors")

def readBytes (root : System.FilePath) (rel anchor : String) (allowEmpty := false) : IO (Except Finding ByteArray) := do
  let anchor := fileAnchor anchor
  if !canonicalRel rel then return .error (inputMalformed "input_paths" "noncanonical relative input path")
  let mut p := root
  match ← regularAncestors root anchor with | .error f => return .error f | .ok () => pure ()
  try
    if (← p.symlinkMetadata).type != .dir then
      return .error (inputUnreadable anchor "input root is not a regular directory")
    let parts := (rel.splitOn "/").toArray
    for i in [:parts.size] do
      p := p / parts[i]!
      let info ← try p.symlinkMetadata catch _ => return .error (inputMissing anchor s!"missing {anchor}")
      if info.type == .symlink || (i + 1 < parts.size && info.type != .dir) ||
          (i + 1 == parts.size && info.type != .file) then
        return .error (inputUnreadable anchor "symlink or nonregular input")
    let bytes ← IO.FS.readBinFile p
    if bytes.size > 16777216 then return .error (inputMalformed anchor "input exceeds 16 MiB bound")
    if bytes.isEmpty && !allowEmpty then return .error (inputEmpty anchor "empty input")
    return .ok bytes
  catch _ => return .error (inputUnreadable anchor s!"cannot read {anchor}")

def readText (root : System.FilePath) (rel anchor : String) (allowEmpty := false) : IO (Except Finding String) := do
  let anchor := fileAnchor anchor
  match ← readBytes root rel anchor allowEmpty with
  | .error f => return .error f
  | .ok b => match String.fromUTF8? b with
    | none => return .error (inputUnreadable anchor "invalid UTF-8")
    | some s => return .ok s

def evidenceText := readEvidence
def policyText := readPolicy

def evidenceFiles := listEvidence

def digest := sha256Hex

def logicalLines (txt : String) : Array String :=
  let xs := (txt.replace "\r\n" "\n").splitOn "\n" |>.toArray
  if xs.back? == some "" then xs.pop else xs

/-- Empty fields are opt-in for tables whose own substantive checks judge them. -/
def table (anchor txt : String) (header : Array String) (allowEmptyFields := false)
    (allowZeroRows := false) : Except Finding (Array (Array String)) := do
  let ls := logicalLines txt
  if ls.isEmpty || ls[0]! != String.intercalate "\t" header.toList then
    throw (inputMalformed anchor "unexpected TSV header")
  let mut rows := #[]
  for line in ls.extract 1 ls.size do
    let row := (line.splitOn "\t").toArray
    if row.size != header.size || (!allowEmptyFields && row.any String.isEmpty) then
      throw (inputMalformed anchor "bad TSV field count or empty required field")
    rows := rows.push row
  if rows.isEmpty && !allowZeroRows then throw (inputEmpty anchor "table has zero rows")
  return rows

def policyToml (inp : CoreIn) (rel : String) : IO (Except Finding Base.Value) := do
  match ← readPolicy inp rel with
  | .error f => return .error f
  | .ok s => return parseTomlStrict ("policy/" ++ rel) s

/-- Fresh duplicate-key validator using public scalar readers. Numbers remain Base integers/floats;
    unlike the permissive Base object reader, this checks decoded keys before constructing a table.
    Score.lean's strict parser is private and is not copied here. -/
private partial def uniqueValue (s : Base.Str) (start depth : Nat) : Except String (Base.Value × Nat) := do
  if depth > 128 then throw "JSON nesting exceeds bound"
  let i := Base.Json.skip s start
  if i >= s.size then throw "truncated JSON"
  let c := s[i]!
  if c == 123 || c == 91 then
    let object := c == 123
    let close := if object then 125 else 93
    let mut pos := Base.Json.skip s (i + 1)
    let mut fields : Array (Base.Str × Base.Value) := #[]
    let mut seen : Std.HashSet String := {}
    let mut values : Array Base.Value := #[]
    if pos < s.size && s[pos]! == close then
      return (if object then .dict fields else .list values, pos + 1)
    repeat
      if object then
        if pos >= s.size || s[pos]! != 34 then throw "object key expected"
        let (key, next) ← (Base.Json.parseString s pos).mapError (fun _ => "invalid JSON string")
        let decoded := Base.text key
        if seen.contains decoded then throw "duplicate JSON key"
        seen := seen.insert decoded
        pos := Base.Json.skip s next
        if pos >= s.size || s[pos]! != 58 then throw "colon expected"
        let (v, next) ← uniqueValue s (pos + 1) (depth + 1)
        fields := fields.push (key, v)
        pos := Base.Json.skip s next
      else
        let (v, next) ← uniqueValue s pos (depth + 1)
        values := values.push v
        pos := Base.Json.skip s next
      if pos >= s.size then throw "truncated JSON container"
      if s[pos]! == close then
        return (if object then .dict fields else .list values, pos + 1)
      if s[pos]! != 44 then throw "comma expected"
      pos := Base.Json.skip s (pos + 1)
  if c == 34 then
    let (v, next) ← (Base.Json.parseString s i).mapError (fun _ => "invalid JSON string")
    return (.str v, next)
  if c == 45 || Base.Json.digit c then
    return ← (Base.Json.parseNumber s i).mapError (fun _ => "invalid JSON number")
  for (word, v) in #[("null", Base.Value.null), ("true", .bool true), ("false", .bool false)] do
    if Base.Json.tokenMatches s i word then return (v, i + word.length)
  throw "invalid JSON token"

def strictJson (s : String) : Except String Base.Value := do
  let chars := Base.str s
  let (v, pos) ← uniqueValue chars 0 0
  if Base.Json.skip chars pos != chars.size then throw "trailing JSON bytes"
  -- The depth bound is enforced before the standard parser sees an untrusted tree.
  let _ ← Lean.Json.parse s
  return v

def intField? (v : Base.Value) (name : String) : Option Int :=
  match valField? v name with | some (.int n) => some n | _ => none

def evidenceJson (inp : CoreIn) (rel : String) : IO (Except Finding Base.Value) := do
  match ← readEvidence inp rel with
  | .error f => return .error f
  | .ok txt => return (strictJson txt).mapError (inputMalformed ("evidence/" ++ rel))

/-- Sorted read-set keys, no duplicate/absent/external values except rubric's explicit external sentinel. -/
def readSet (anchor txt : String) : Except Finding (Array (String × String)) := do
  let mut rows := #[]
  let mut previous := ""
  for line in logicalLines txt do
    match line.splitOn "  " with
    | [sha, key] =>
      if key.isEmpty || key <= previous || (!isHexLower64 sha && !(sha == "<external>" && key.startsWith "rubric:")) then
        throw (inputMalformed anchor "invalid, duplicate or unsorted read-set key/digest")
      previous := key
      rows := rows.push (key, sha)
    | _ => throw (inputMalformed anchor "expected digest, two spaces, key")
  if rows.isEmpty then throw (inputEmpty anchor "read set has zero keys")
  return rows

structure GateSchedule where
  start : Int
  bar : Int
  minorPoints : Int
  materialPoints : Int × Int
  rubricSha : String
  deriving Inhabited

def parseSchedule (v : Base.Value) : Except Finding GateSchedule := do
  let bad := inputMalformed "policy/GATE-SCHEDULE.toml" "expected R587 schedule and full rubric digest"
  let some start := intField? v "start" | throw bad
  let some bar := intField? v "bar" | throw bad
  let some minorPoints := intField? v "minor_points" | throw bad
  let some ps := valField? v "material_points" >>= valList? | throw bad
  let #[.int lo, .int hi] := ps | throw bad
  let some rubricSha := valFieldStr? v "rubric_sha256" | throw bad
  if start != 100 || bar != 95 || minorPoints != 1 || lo != 2 || hi != 5 || !isHexLower64 rubricSha then throw bad
  return { start, bar, minorPoints, materialPoints := (lo, hi), rubricSha }

/-- Arbitrary external identities are hashed as identities, never used as unchecked key fragments. -/
def identityAnchor (s : String) : String :=
  if (anchorForm? s).isSome && !s.contains ':' then s else hashAnchor s

/-- The pure score calculation sums every listed point, including departure points. -/
def scoreGate (schedule : GateSchedule) (fam rubric : String) (doc : Base.Value) : Array Finding := Id.run do
  let emit := fun cause => ({ key := mkKey cause [fam], msg := cause ++ ": " ++ fam } : Finding)
  let some score := intField? doc "score" | return #[emit "malformed"]
  let some findings := valField? doc "findings" | return #[emit "malformed"]
  let some material := valField? findings "material" >>= valList? | return #[emit "malformed"]
  let some minor := valField? findings "minor" >>= valList? | return #[emit "malformed"]
  let mut out := #[]
  let mut sum : Int := 0
  if material.size + minor.size > 10000 then return #[emit "malformed"]
  let mut ids : Std.HashSet String := {}
  for (items, isMaterial) in #[(material, true), (minor, false)] do
    for item in items do
      let some id := valFieldStr? item "id" | return #[emit "malformed"]
      let some kind := valFieldStr? item "kind" | return #[emit "malformed"]
      let some place := valFieldStr? item "at" | return #[emit "malformed"]
      let some pts := intField? item "points" | return #[emit "malformed"]
      if id.isEmpty || kind.isEmpty || place.isEmpty || ids.contains id then return #[emit "malformed"]
      ids := ids.insert id
      sum := sum + pts
      if (isMaterial && (pts < schedule.materialPoints.1 || pts > schedule.materialPoints.2)) ||
          (!isMaterial && kind != "departure" && pts != schedule.minorPoints) then
        out := out.push { key := mkKey "points_out_of_range" [fam, if id == "A-76" || isUnitId id then hashAnchor id else identityAnchor id], msg := "finding points outside schedule" }
  if score < 0 || score > 100 then out := out.push (emit "out_of_range")
  if score != schedule.start - sum then out := out.push (emit "not_reproducible")
  if score < schedule.bar then out := out.push (emit "below_bar")
  if rubric != schedule.rubricSha then out := out.push (emit "schedule_mismatch")
  return out

def core (inp : CoreIn) (u : BookIUnit) : IO CoreOut := do
  let schedule ← match ← policyToml inp "GATE-SCHEDULE.toml" with
    | .error f => return CoreOut.ofFindings #[f]
    | .ok v => match parseSchedule v with
      | .error f => return CoreOut.ofFindings #[f]
      | .ok s => pure s
  let rel := s!"reads/read-sets/{u.short}.txt"
  let rs ← match ← readEvidence inp rel with
    | .error f => return CoreOut.ofFindings #[f]
    | .ok txt => match readSet ("evidence/" ++ rel) txt with
      | .error f => return CoreOut.ofFindings #[f]
      | .ok r => pure r
  let rubric := ((rs.find? (·.1 == "rubric:gate")).map (·.2)).getD "<external>"
  let mut fs := #[]
  for fam in #["claude", "astra"] do
    let rel := s!"reads/gates/{fam}/{u.short}.json"
    match ← readEvidence inp rel with
    | .error f => fs := fs.push f
    | .ok txt => match strictJson txt with
      | .error _ => fs := fs.push { key := mkKey "malformed" [fam], msg := "invalid/duplicate-key JSON gate" }
      | .ok doc => fs := fs ++ scoreGate schedule fam rubric doc
  return CoreOut.ofFindings fs

def control : Control := {
  id := "A-76", family := "read", scope := "unit"
  control := "Every required unit read scores at least 95 from the sum of its finding points"
  redWhen := "a score is malformed, below 95, inconsistent or bound to another rubric"
  upstream := "unit gates and gate schedule", release := "v1"
  edges := #[{
    id := "read_score", fromPats := #["read:u:claude", "read:u:astra", "readfolder:u", "policy", "evidence"],
    toPat := "clear:u", check := "read_score", status := .built, order := 540 }]
  routes := #[{
    check := "read_score", clean := "testdata/chain/A-76/clean", plant := "testdata/chain/A-76/plant-below",
    target := "clear:I.1", key := "below_bar:astra" }]
  plants := (#[
    ("sum", "not_reproducible:claude"), ("points", "points_out_of_range:claude:F1"),
    ("float", "malformed:claude"), ("bare-ids", "malformed:claude"),
    ("schedule", "schedule_mismatch:claude"), ("out-of-range", "out_of_range:claude"),
    ("duplicate", "malformed:claude"),
    ("missing", "input_missing:evidence/reads/gates/claude/I.1.json"),
    ("empty", "input_empty:evidence/reads/gates/claude/I.1.json"),
    ("unreadable", "input_unreadable:evidence/reads/gates/claude/I.1.json"),
    ("malformed-policy", "input_malformed:policy/GATE-SCHEDULE.toml"),
    ("missing-policy", "input_missing:--policy"), ("missing-evidence", "input_missing:--evidence"),
    ("empty-set", "input_empty:evidence/reads/read-sets/I.1.txt"), ("reordered", "below_bar:astra"),
    ("decimal-anchor", "points_out_of_range:claude:h548108961358"),
    ("integer-float", "malformed:claude"), ("score-null", "malformed:claude"), ("score-string", "malformed:claude"),
    ("material-points", "points_out_of_range:claude:M1"), ("missing-id", "malformed:claude"),
    ("missing-points", "malformed:claude"), ("external-rubric", "schedule_mismatch:claude"),
    ("no-evidence", "input_missing:--evidence")
  ].map fun (name, key) => {
      check := "read_score", fixture := "testdata/chain/A-76/plant-" ++ name,
      target := "clear:I.1", key })
  inputs := #["--evidence:reads/", "--policy:GATE-SCHEDULE.toml"]
  causes := #["malformed", "out_of_range", "points_out_of_range", "not_reproducible", "below_bar", "schedule_mismatch"]
  cores := #[("read_score", .unit core)]
}
end V1.Controls.A76

/-! ## Adapter -/
-- The frozen fileCoreAdapter binds control.cores; no hand binding.
