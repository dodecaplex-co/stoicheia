import V1.Controls.Core
import V1.Controls.Adapt
import V1.Cut

namespace V1.Controls.B08
open V1 V1.Chain V1.Controls

/-! ## Core -/

-- Batch helpers live here once; B09/B20/B27/B40 import this file.
def liftE {α : Type} (x : Except Finding α) : ExceptT Finding IO α := ExceptT.mk (pure x)

def fail (cause anchor msg : String) : Finding := ⟨mkKey cause [anchor], msg⟩

def safeRel (s : String) : Bool :=
  !s.isEmpty && !(System.FilePath.mk s).isAbsolute && !s.contains '\\' && !s.contains ':' &&
  (s.splitOn "/").all (fun p => !p.isEmpty && p != "." && p != "..") &&
  !s.any (fun c => Base.Unicode.isspace c.toNat || c.toNat == 0)

def checkedBytes (root : System.FilePath) (rel anchor : String) : IO (Except Finding ByteArray) := do
  if !safeRel rel then return .error (inputMalformed anchor "non-canonical relative path")
  let mut p := root
  -- Inspect every component, including the root. Never follow an internal symlink.
  for part in "" :: rel.splitOn "/" do
    if !part.isEmpty then p := p / part
    let md ← try pure (some (← p.symlinkMetadata)) catch _ => pure none
    let some md := md | return .error (inputMissing anchor s!"missing {anchor}")
    if md.type == .symlink || (md.type != .dir && md.type != .file) then
      return .error (inputUnreadable anchor s!"non-regular input {anchor}")
  if !(← isRegularFile p) then return .error (inputUnreadable anchor s!"not a regular file: {anchor}")
  try return .ok (← IO.FS.readBinFile p)
  catch _ => return .error (inputUnreadable anchor s!"cannot read {anchor}")

def checkedText (root : System.FilePath) (rel anchor : String) : IO (Except Finding String) := do
  match ← checkedBytes root rel anchor with
  | .error f => return .error f
  | .ok b =>
    if b.isEmpty then return .error (inputEmpty anchor s!"empty {anchor}")
    match String.fromUTF8? b with
    | some s => return .ok s
    | none => return .error (inputUnreadable anchor s!"not UTF-8: {anchor}")

def evidenceText := readEvidence
def policyText := readPolicy

/-- I0 step 17b (CONFLICTS part 7, as W03's X07 and W10a's B-88): the parseTsvStrict twin went at step 14, but B-08's
    rule is stricter than Core part 7's (every empty field refused, not only an empty last one), so B-08 keeps it under
    its own name; the body is the twin's, unchanged. -/
private def strictTsv (anchor : String) (txt : String) (header : Array String) :
    Except Finding (Array (Array String)) := do
  let mut ls := txt.splitOn "\n"
  if ls.getLast? == some "" then ls := ls.dropLast
  if ls.head? != some (String.intercalate "\t" header.toList) then
    throw (inputMalformed anchor "wrong TSV header")
  let mut rows := #[]
  for l in ls.drop 1 do
    let cols := (l.splitOn "\t").toArray
    if cols.size != header.size || cols.any String.isEmpty then
      throw (inputMalformed anchor "wrong TSV row shape or empty field")
    rows := rows.push cols
  if rows.isEmpty then throw (inputEmpty anchor "TSV has no rows")
  return rows

def tsv := strictTsv

def toml := parseTomlStrict
def req (anchor : String) (v : Base.Value) (key : String) : Except Finding String := do
  let some s := valFieldStr? v key | throw (inputMalformed anchor s!"missing string {key}")
  if s.isEmpty then throw (inputMalformed anchor s!"empty string {key}")
  return s

def tables (anchor : String) (v : Base.Value) (key : String) : Except Finding (Array Base.Value) := do
  let some xs := valField? v key >>= valList? | throw (inputMalformed anchor s!"missing table array {key}")
  if xs.isEmpty then throw (inputEmpty anchor s!"empty {key}")
  if xs.any (fun x => (valDict? x).isNone) then throw (inputMalformed anchor "expected tables")
  return xs

def digestField (anchor : String) (v : Base.Value) (key : String) : Except Finding String := do
  let s ← req anchor v key
  if !isHexLower64 s then throw (inputMalformed anchor s!"invalid SHA-256 {key}")
  return s

def instant (anchor s : String) : Except Finding Instant :=
  match parseRfc3339 s with
  | some t => .ok t
  | none => .error (inputMalformed anchor "invalid RFC 3339 time")

def evaluation (inp : CoreIn) : Except Finding Instant := do
  let some s := inp.at? | throw (inputMissing "--at" "pass --at ISO")
  instant "--at" s

def unique (xs : Array String) : Bool :=
  (xs.foldl (fun acc s => if acc.contains s then acc else acc.push s) (#[] : Array String)).size == xs.size

def hex40 (s : String) : Bool := s.length == 40 && s.toList.all isHexLower

/-- Lean's JSON parser supplies syntax validation. This additional lexical walk rejects repeated decoded
    object keys at every nesting level, before a map could overwrite the earlier observation. -/
def strictJson (anchor txt : String) : Except Finding Lean.Json := do
  let bad := inputMalformed anchor "invalid JSON or duplicate object key"
  let j ← (Lean.Json.parse txt).mapError (fun _ => bad)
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
      i := i+1
      while i < cs.size && cs[i]! != '"' do
        if cs[i]! == '\\' then i := i+1
        i := i+1
      let mut after := i+1
      while after < cs.size && cs[after]!.isWhitespace do after := after+1
      if after < cs.size && cs[after]! == ':' then
        let some (true, keys) := frames.back? | throw bad
        let keyJson ← (Lean.Json.parse (String.ofList (cs.extract start (i+1)).toList)).mapError (fun _ => bad)
        let key ← keyJson.getStr?.mapError (fun _ => bad)
        if keys.contains key then throw bad
        frames := frames.set! (frames.size-1) (true, keys.push key)
    i := i+1
  return j

def observation := readObservation

/-- Each run owns an atomically created directory, including across processes using the same installation.
    Randomness names staging only; evaluation time, finding keys and checked bytes never depend on it. -/
def withPrivateWork {α : Type} (inp : CoreIn) (id : String)
    (action : System.FilePath → System.FilePath → IO (Except Finding α)) : IO (Except Finding α) := do
  let some root ← checkerInstallRoot?
    | return .error (inputMissing "checker/work" "installed checker root unavailable")
  let parent := root / ".control-work" / id
  if ← pathsOverlapOrSame inp.tree parent then
    return .error (inputUnreadable "checker/work" "checker work overlaps judged tree")
  try
    IO.FS.createDirAll parent
    let mut chosen : Option System.FilePath := none
    for _ in [:32] do
      let nonce ← IO.rand 0 18446744073709551615
      let candidate := parent / s!"run-{nonce}"
      try
        IO.FS.createDirAll parent
        IO.FS.createDir candidate
        chosen := some candidate
        break
      catch _ => pure ()
    let some work := chosen | return .error (inputUnreadable "checker/work" "cannot allocate private work")
    try return ← action root work
    finally removePathRec work
  catch _ => return .error (inputUnreadable "checker/work" "private work operation failed")
  finally
    -- The last concurrent run removes the ID parent. Never remove another live run's directory.
    try IO.FS.removeDir parent catch _ => pure ()

/-- Use the public cut implementation and the installed include list. No lake, no candidate checker lookup. -/
def cutManifest (inp : CoreIn) : IO (Except Finding String) :=
  withPrivateWork inp "B-08" fun root work => do
    let inc := root / "book-I-include.txt"
    let (o, _) ← cutTree inp.tree inc (work / "cut")
    if o != .pass then return .error (inputMalformed "cut/MANIFEST.tsv" "installed include rules cannot cut this tree")
    checkedText (work / "cut") "MANIFEST.tsv" "cut/MANIFEST.tsv"

structure SignedPage where
  unit : String
  pageSha : String
  covered : Array (String × String)

private def signedPages (v : Base.Value) : Except Finding (Array SignedPage) := do
  let a := "evidence/release/signoff/I.toml"
  let ps ← tables a v "page"
  let mut out := #[]
  for p in ps do
    let unit ← req a p "unit"
    let pageSha ← digestField a p "page_sha256"
    let some cv := valField? p "covered" >>= valDict? | throw (inputMalformed a "missing covered table")
    if cv.isEmpty then throw (inputEmpty a "covered table has no files")
    let mut covered := #[]
    for (path, value) in cv do
      let some sha := valStr? value | throw (inputMalformed a "covered digest not a string")
      if !safeRel path || !isHexLower64 sha then throw (inputMalformed a "invalid covered path or digest")
      covered := covered.push (path, sha)
    out := out.push { unit, pageSha, covered }
  if !unique (out.map (·.unit)) then throw (inputMalformed a "duplicate signed unit")
  return out

private def pathAnchor (rel : String) : String :=
  if (anchorForm? rel).isSome then rel else "./" ++ rel

def core (inp : CoreIn) : IO CoreOut := do
  let result : ExceptT Finding IO CoreOut := do
    let txt ← ExceptT.mk (readEvidence inp "release/signoff/I.toml")
    let v ← liftE (toml "evidence/release/signoff/I.toml" txt)
    let a := "evidence/release/signoff/I.toml"
    let schema ← liftE (req a v "schema")
    let book ← liftE (req a v "book")
    if schema != "stoicheia.signoff/1" || book != "I" then throw (inputMalformed a "wrong signoff schema/book")
    let packet ← liftE (digestField a v "packet_sha256")
    let cut ← liftE (digestField a v "cut_sha256")
    let ruling ← liftE (req a v "ruling")
    let signed ← liftE (req a v "signed_at" >>= instant a)
    let now ← liftE (evaluation inp)
    if !signed.le now then throw (inputMalformed a "signoff is after evaluation")
    let pages ← liftE (signedPages v)
    let authority ← ExceptT.mk inp.authority
    let grant := "signoff:I:" ++ String.ofList ((Base.Sha256.digest txt.toUTF8).toList.take 16)
    let mut fs := #[]
    if !(authority.grants grant).contains ruling then fs := fs.push (fail "unapproved" "signoff" "no eligible grant for these signoff bytes")
    if inp.units.isEmpty then throw (inputEmpty "units/units.json" "no Book I units")
    let manifest ← ExceptT.mk (readEvidence inp "release/packet/MANIFEST.tsv")
    let rows ← liftE (tsv "evidence/release/packet/MANIFEST.tsv" manifest #["path", "sha256"])
    if !unique (rows.map (·[0]!)) then throw (inputMalformed "evidence/release/packet/MANIFEST.tsv" "duplicate packet path")
    if Base.Sha256.digest manifest.toUTF8 != packet then fs := fs.push (fail "packet_mismatch" "manifest" "reading packet digest differs")
    for row in rows do
      if !safeRel row[0]! || !isHexLower64 row[1]! then throw (inputMalformed "evidence/release/packet/MANIFEST.tsv" "invalid packet row")
      let anchor := pathAnchor row[0]!
      let bytes ← ExceptT.mk (checkedBytes inp.tree row[0]! anchor)
      if bytes.isEmpty then throw (inputEmpty anchor "empty reading-packet tree input")
      if Base.Sha256.digest bytes != row[1]! then
        fs := fs.push (fail "packet_mismatch" (anchor ++ ":head") "packet file bytes differ")
    for u in inp.units do
      let pagePath := s!"book/I/{pad2 u.num}.md"
      let recordPath := s!"review/I/{pad2 u.num}.toml"
      let some p := pages.find? (fun p => p.unit == u.short)
        | fs := fs.push (fail "missing_page" u.short "unit has no signed page"); continue
      let bytes ← ExceptT.mk (checkedBytes inp.tree pagePath pagePath)
      if bytes.isEmpty then throw (inputEmpty pagePath "empty signed page")
      if Base.Sha256.digest bytes != p.pageSha then
        fs := fs.push (fail "stale_page" (u.short ++ ":" ++ pagePath ++ ":head") "signed page bytes differ")
      for required in #[pagePath, recordPath] do
        if !(p.covered.map (·.1)).contains required || !(rows.map (·[0]!)).contains required then
          throw (inputMalformed a "page and record must be covered and in the reading packet")
      -- Every packet file owned by the unit must be covered, with the same approved digest.
      for row in rows do
        let owners := inp.fileToNodes.getD row[0]! #[]
        if owners.any (fun n => (n.splitOn ":").contains u.short) then
          if !p.covered.contains (row[0]!, row[1]!) then throw (inputMalformed a "packet unit file omitted from covered set")
      for (path, sha) in p.covered do
        if !rows.any (fun r => r[0]! == path && r[1]! == sha) then throw (inputMalformed a "covered file absent from packet")
        let anchor := pathAnchor path
        let b ← ExceptT.mk (checkedBytes inp.tree path anchor)
        if b.isEmpty then throw (inputEmpty anchor "empty covered file")
        if Base.Sha256.digest b != sha then fs := fs.push (fail "stale_covered" (u.short ++ ":" ++ anchor ++ ":head") "covered bytes differ")
    for p in pages do
      if !inp.units.any (fun u => u.short == p.unit) then
        fs := fs.push (fail "extra_page" (hashAnchor p.unit) "signed page is outside Book I unit set")
    let cm ← ExceptT.mk (cutManifest inp)
    if Base.Sha256.digest cm.toUTF8 != cut then fs := fs.push (fail "cut_mismatch" "manifest" "cut identity differs")
    return CoreOut.ofFindings fs
  match ← result.run with
  | .ok out => return out
  | .error f => return CoreOut.ofFindings #[f]

def control : Control := {
  id := "B-08", family := "release", scope := "global", control := "Owner signoff binds every page, reading packet and public cut"
  redWhen := "missing, stale or unapproved signoff", upstream := "tree, packet, policy, evaluation", release := "v1"
  edges := #[{ id := "owner_signoff", fromPats := #["page:u", "record:u", "proof:u", "text:u", "commentary:u", "figures:u", "foundations", "companions", "certificate", "graph", "axioms-doc", "overlaps", "index", "book:I", "release-inputs", "policy", "checker", "evaluation"], toPat := "release:v1", check := "owner_signoff", status := .built, order := 1000 }]
  routes := #[{ check := "owner_signoff", clean := "testdata/chain/B-08/clean", plant := "testdata/chain/B-08/plant-page", target := "release:v1", key := "stale_page:I.1:book/I/01.md:head" }]
  plants := #[
    { check := "owner_signoff", fixture := "testdata/chain/B-08/plant-authority-schema", target := "release:v1", key := "input_malformed:policy/AUTHORITY.toml" },
    { check := "owner_signoff", fixture := "testdata/chain/B-08/plant-cut", target := "release:v1", key := "cut_mismatch:manifest" },
    { check := "owner_signoff", fixture := "testdata/chain/B-08/plant-digits", target := "release:v1", key := "extra_page:h656742363093" },
    { check := "owner_signoff", fixture := "testdata/chain/B-08/plant-empty", target := "release:v1", key := "input_empty:evidence/release/signoff/I.toml" },
    { check := "owner_signoff", fixture := "testdata/chain/B-08/plant-future-grant", target := "release:v1", key := "unapproved:signoff" },
    { check := "owner_signoff", fixture := "testdata/chain/B-08/plant-grant", target := "release:v1", key := "unapproved:signoff" },
    { check := "owner_signoff", fixture := "testdata/chain/B-08/plant-malformed", target := "release:v1", key := "input_malformed:evidence/release/signoff/I.toml" },
    { check := "owner_signoff", fixture := "testdata/chain/B-08/plant-missing-at", target := "release:v1", key := "input_missing:--at" },
    { check := "owner_signoff", fixture := "testdata/chain/B-08/plant-missing-authority", target := "release:v1", key := "input_missing:policy/AUTHORITY.toml" },
    { check := "owner_signoff", fixture := "testdata/chain/B-08/plant-missing-evidence", target := "release:v1", key := "input_missing:--evidence" },
    { check := "owner_signoff", fixture := "testdata/chain/B-08/plant-missing-manifest", target := "release:v1", key := "input_missing:evidence/release/packet/MANIFEST.tsv" },
    { check := "owner_signoff", fixture := "testdata/chain/B-08/plant-missing-page", target := "release:v1", key := "input_missing:book/I/01.md" },
    { check := "owner_signoff", fixture := "testdata/chain/B-08/plant-missing-signoff", target := "release:v1", key := "input_missing:evidence/release/signoff/I.toml" },
    { check := "owner_signoff", fixture := "testdata/chain/B-08/plant-policy-root", target := "release:v1", key := "input_missing:--policy" },
    { check := "owner_signoff", fixture := "testdata/chain/B-08/plant-record", target := "release:v1", key := "stale_covered:I.1:review/I/01.toml:head" },
    { check := "owner_signoff", fixture := "testdata/chain/B-08/plant-reorder", target := "release:v1", key := "stale_page:I.1:book/I/01.md:head" },
    { check := "owner_signoff", fixture := "testdata/chain/B-08/plant-unreadable", target := "release:v1", key := "input_unreadable:evidence/release/signoff/I.toml" },
  ]
  inputs := #["book/I/NN.md", "review/I/NN.toml", "covered paths and installed include selection (see NOTES.md)", "--evidence:release/signoff/I.toml", "--evidence:release/packet/MANIFEST.tsv", "--policy:AUTHORITY.toml", "--at"]
  compared := #[{ check := "owner_signoff", input := "book/I/NN.md" }, { check := "owner_signoff", input := "review/I/NN.toml" }]
  causes := #["unapproved", "missing_page", "extra_page", "stale_page", "stale_covered", "packet_mismatch", "cut_mismatch"]
  cores := #[("owner_signoff", .global core)]
}

end V1.Controls.B08

/-! ## Adapter -/
-- File-tier adapter is generated from control.cores by All.allChecks.
