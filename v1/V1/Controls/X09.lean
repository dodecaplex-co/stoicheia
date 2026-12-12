import V1.Score
import V1.Controls.Core
import V1.Controls.Adapt

namespace V1.Controls.X09
open V1 V1.Chain V1.Controls

/-! ## Core -/

/-- Logical paths are canonical; policy and captures cannot escape their selected roots. -/
def relativePath (s : String) : Bool :=
  !s.isEmpty && !(System.FilePath.mk s).isAbsolute && !s.contains '\\' && !s.contains ':' &&
  !(s.toList.any fun c => c.isWhitespace || c.toNat < 32 || c.toNat == 127) &&
  (s.splitOn "/").all (fun x => !x.isEmpty && x != "." && x != "..")

def finding (cause : String) (anchors : List String := []) (msg : String := "") : Finding :=
  { key := mkKey cause anchors, msg := if msg.isEmpty then cause else msg }

def treeAnchor (rel : String) : String :=
  if rel.contains '/' || rel == "RELEASE-NOTES.md" then rel else "./" ++ rel

def readStrict (root : System.FilePath) (rel anchor : String) : IO (Except Finding String) := do
  if !relativePath rel then return .error (inputMalformed anchor "noncanonical path")
  let mut p := root
  for seg in rel.splitOn "/" do
    p := p / seg
    if ← isSymlinkPath p then return .error (inputUnreadable anchor "symlink input")
  if !(← p.pathExists) then return .error (inputMissing anchor s!"missing {anchor}")
  if !(← isRegularFile p) then return .error (inputUnreadable anchor s!"not a regular file: {anchor}")
  match ← readUtf8File p with
  | .error _ => return .error (inputUnreadable anchor s!"unreadable UTF-8: {anchor}")
  | .ok s =>
    if s.isEmpty then return .error (inputEmpty anchor s!"empty {anchor}")
    return .ok s

def policyDoc (inp : CoreIn) (rel : String) : IO (Except Finding Base.Value) := do
  return (← readPolicy inp rel).bind (parseTomlStrict ("policy/" ++ rel))

def evidenceDoc (inp : CoreIn) (rel : String) : IO (Except Finding Base.Value) := do
  return (← readEvidence inp rel).bind (parseTomlStrict ("evidence/" ++ rel))

def str (d : Base.Value) (k : String) : String := (valFieldStr? d k).getD ""
def arr (d : Base.Value) (k : String) : Array Base.Value := ((valField? d k).bind valList?).getD #[]
def nat? (d : Base.Value) (k : String) : Option Nat := do
  let .int n ← valField? d k | none
  if n < 0 then none else some n.toNat

def bool? (d : Base.Value) (k : String) : Option Bool := do
  let .bool b ← valField? d k | none
  some b

def required (d : Base.Value) (keys : Array String) : Bool := keys.all fun k => !(trimStr (str d k)).isEmpty

def rows (anchor : String) (d : Base.Value) (key : String) (allowEmpty : Bool := false) : Except Finding (Array Base.Value) := do
  let some xs := valField? d key >>= valList? | throw (inputMalformed anchor s!"missing [[{key}]] array")
  if !allowEmpty && xs.isEmpty then throw (inputEmpty anchor s!"empty {key} array")
  if !(xs.all fun x => (valDict? x).isSome) then throw (inputMalformed anchor s!"non-table {key}")
  return xs

/-- R610.9 read-copy projection. No staging, build or writes in the candidate. Same inventory as treeSha256. -/
def readCopyInventory (inp : CoreIn) : IO (Except Finding (Array (String × String))) := do
  let pol ← match ← policyDoc inp "READ-COPY.toml" with
    | .error e => return .error e
    | .ok d => pure d
  if str pol "path" != "RELEASE-NOTES.md" || !required pol #["prefix", "suffix", "placeholder"] ||
      (#[str pol "prefix", str pol "suffix", str pol "placeholder"]).any (fun s => s.contains '\n' || s.contains '\r') then
    return .error (inputMalformed "policy/READ-COPY.toml" "required single-line signoff policy")
  let text ← match ← readStrict inp.tree "RELEASE-NOTES.md" "RELEASE-NOTES.md" with
    | .error e => return .error e
    | .ok s => pure s
  let pre := str pol "prefix"; let suf := str pol "suffix"
  let mut matched := 0
  let mut out : Array String := #[]
  for line in text.splitOn "\n" do
    if line.startsWith pre && line.endsWith suf && line.length > pre.length + suf.length then
      if (line.splitOn pre).length != 2 || (line.splitOn suf).length != 2 then
        return .error (finding "read_copy_undefined")
      matched := matched + 1
      out := out.push (pre ++ str pol "placeholder" ++ suf)
    else out := out.push line
  if matched != 1 then return .error (finding "read_copy_undefined")
  let transformed := String.intercalate "\n" out.toList
  let entries ← try walkTreeEntries inp.tree defaultSkipDirs checkerRootSkipDirs catch _ => return .error (inputUnreadable "tree" "cannot enumerate read copy")
  for (rel, kind) in entries do
    if inp.fixtureMode && rel.startsWith ".v1-inputs/" then continue
    if !relativePath rel then return .error (inputMalformed "./" "noncanonical read-copy file name")
    if kind != .file then return .error (inputUnreadable (treeAnchor rel) "nonregular read-copy entry")
  let files := entries.map (·.1)
  let mut manifest : Array (String × String) := #[]
  for rel in files do
    -- .v1-inputs is outside the judged fixture payload, as with the frozen input resolver.
    if inp.fixtureMode && rel.startsWith ".v1-inputs/" then continue
    let bytes ← if rel == "RELEASE-NOTES.md" then pure transformed.toUTF8 else
      try IO.FS.readBinFile (inp.tree / rel) catch _ => return .error (inputUnreadable (treeAnchor rel) "cannot hash read-copy file")
    manifest := manifest.push (rel, Base.Sha256.digest bytes)
  return .ok manifest

def inventorySha (xs : Array (String × String)) : String :=
  Base.Sha256.digest (String.join (xs.toList.map fun (rel, dig) => dig ++ "  " ++ rel ++ "\n")).toUTF8

def readCopySha (inp : CoreIn) : IO (Except Finding String) := do
  return (← readCopyInventory inp).map inventorySha

/-- The captured full anonymous inventory makes byte-binding findings name the actual changed content. -/
def compareReadCopy (inp : CoreIn) (current : Array (String × String)) : IO CoreOut := do
  let txt ← match ← readEvidence inp "reads/READ-SET-book-I.txt" with
    | .error e => return .ofFindings #[e]
    | .ok t => pure t
  let mut expected : Array (String × String) := #[]
  for line in (txt.splitOn "\n").filter (!·.isEmpty) do
    let [dig, rel] := line.splitOn "  " | return .ofFindings #[inputMalformed "evidence/reads/READ-SET-book-I.txt" "inventory row"]
    if !isHexLower64 dig || !relativePath rel || expected.any (·.1 == rel) then
      return .ofFindings #[inputMalformed "evidence/reads/READ-SET-book-I.txt" "invalid or duplicate inventory path"]
    expected := expected.push (rel, dig)
  if expected.isEmpty then return .ofFindings #[inputEmpty "evidence/reads/READ-SET-book-I.txt" "empty read-copy inventory"]
  let mut fs := #[]
  for (rel, dig) in expected do
    match current.find? (·.1 == rel) with
    | none => fs := fs.push (inputMissing (treeAnchor rel) "file in read-copy inventory is absent")
    | some (_, actual) =>
      if actual != dig then
        let bytes ← try IO.FS.readBinFile (inp.tree / rel) catch _ => return .ofFindings #[inputUnreadable (treeAnchor rel) "cannot compare captured file"]
        match String.fromUTF8? bytes with
        | some text => fs := fs.push (finding "read_copy_changed" [treeAnchor rel, hashAnchor text])
        | none => fs := fs.push (finding "read_copy_changed" [treeAnchor rel, "binary"])
  for (rel, _) in current do
    if !(expected.any (·.1 == rel)) then fs := fs.push (finding "read_copy_changed" [treeAnchor rel, "added"])
  return .ofFindings fs

structure GateReport where
  path : String
  report : ReaderReport
  launch : Base.Value
  manifest : Base.Value
  deriving Inhabited

/-- Shared direct-run loader. Launches, manifest and report digests must agree; trial reports never score. -/
def loadGateReports (inp : CoreIn) : IO (Except Finding (Array GateReport)) := do
  let ld ← match ← evidenceDoc inp "reads/book/LAUNCH.toml" with
    | .error e => return .error e
    | .ok d => pure d
  let ls ← match rows "evidence/reads/book/LAUNCH.toml" ld "launch" with
    | .error e => return .error e
    | .ok xs => pure xs
  let md ← match ← evidenceDoc inp "wholebook/I/MANIFEST.toml" with
    | .error e => return .error e
    | .ok d => pure d
  let ms ← match rows "evidence/wholebook/I/MANIFEST.toml" md "reader" with
    | .error e => return .error e
    | .ok xs => pure xs
  let pinText ← match ← readPolicy inp "READ-COPY.toml" with
    | .error e => return .error e
    | .ok t => pure t
  let pin := Base.Sha256.digest pinText.toUTF8
  let mut out := #[]
  let mut seen : Array String := #[]
  let mut jobs : Array String := #[]
  for l in ls do
    if !(#["yes", "no"].contains (str l "gate")) then
      return .error (inputMalformed "evidence/reads/book/LAUNCH.toml" "gate must be yes or no")
    if str l "gate" == "no" then continue
    let path := str l "report"
    if !relativePath path then return .error (inputMalformed "evidence/reads/book/LAUNCH.toml" "noncanonical report path")
    if !path.startsWith "reads/book/" || !path.endsWith ".md" || seen.contains path then
      return .error (finding "read_manifest_mismatch" ["evidence/reads/book/LAUNCH.toml"])
    seen := seen.push path
    if jobs.contains (str l "job") then return .error (finding "read_manifest_mismatch" ["evidence/reads/book/LAUNCH.toml"])
    jobs := jobs.push (str l "job")
    if !required l #["job", "role", "model", "started_at", "rubric_sha256", "prompt_sha256", "report_sha256", "read_copy_policy_sha256"] ||
        (parseRfc3339 (str l "started_at")).isNone then
      return .error (inputMalformed "evidence/reads/book/LAUNCH.toml" "incomplete gate launch")
    if !isHexLower64 (str l "read_copy_policy_sha256") then
      return .error (inputMalformed "evidence/reads/book/LAUNCH.toml" "missing pre-read policy pin")
    if str l "read_copy_policy_sha256" != pin then return .error (finding "read_copy_policy_changed")
    let hits := ms.filter fun m => str m "report" == path
    if hits.size != 1 then return .error (finding "read_manifest_mismatch" ["evidence/" ++ path])
    let m := hits[0]!
    if !(#["role", "model", "started_at", "rubric_sha256", "prompt_sha256", "report_sha256"].all fun k => str m k == str l k) then
      return .error (finding "read_manifest_mismatch" ["evidence/" ++ path])
    let text ← match ← readEvidence inp path with
      | .error e => return .error e
      | .ok t => pure t
    if !isHexLower64 (str m "report_sha256") || Base.Sha256.digest text.toUTF8 != str m "report_sha256" then
      return .error (finding "read_manifest_mismatch" ["evidence/" ++ path])
    let r ← match parseReaderText text path path (Base.Sha256.digest text.toUTF8) with
      | .error _ => return .error (inputMalformed ("evidence/" ++ path) "invalid report")
      | .ok r => pure r
    if r.errors.isEmpty && (r.role?.getD "" != str l "role" || (!(trimStr (r.model?.getD "")).isEmpty && r.model?.getD "" != str l "model")) then
      return .error (finding "read_manifest_mismatch" ["evidence/" ++ path])
    out := out.push {path, report := r, launch := l, manifest := m}
  if out.isEmpty then return .error (inputEmpty "evidence/reads/book/LAUNCH.toml" "no gate reports")
  if seen.size != ms.size then return .error (finding "read_manifest_mismatch" ["evidence/wholebook/I/MANIFEST.toml"])
  for role in #["opus", "astra", "neon"] do
    let rs := out.filter fun r => str r.launch "role" == role
    if rs.isEmpty then return .error (finding "absent" [role])
    if rs.size > 1 then return .error (finding "duplicate_role" [role])
  if out.size != 3 then return .error (finding "unknown_role" ["launch"])
  let readers ← match ← policyDoc inp "READERS.toml" with
    | .error e => return .error e
    | .ok d => pure d
  let roles := arr readers "role"
  if nat? readers "bar_q" != some bookBarQ || roles.size != 3 ||
      !(#["opus", "astra", "neon"].all fun n => (roles.filter fun r => str r "name" == n).size == 1) ||
      !(roles.all fun r => required r #["ruling"] && !(arr r "approved_models").isEmpty && (arr r "approved_models").all (fun v => (valStr? v).any (fun s => !(trimStr s).isEmpty))) then
    return .error (inputMalformed "policy/READERS.toml" s!"exactly three approved roles and bar_q={bookBarQ} required")
  for gr in out do
    let r := gr.report
    if !r.errors.isEmpty then continue
    let role := r.role?.getD "unknown"
    if r.family? != some role then return .error (finding "family_mismatch" [role])
    if r.scope? != some "book:I" then return .error (finding "scope_not_whole_book" [role])
    let rp := roles.find? fun p => str p "name" == role
    if !(arr (rp.getD .null) "approved_models").any (fun v => valStr? v == r.model?) then
      return .error (finding "unapproved_model" [role])
  return .ok out

def checkReaderRoles (policy : Base.Value) (sha : String) (reports : Array GateReport) : Array Finding := Id.run do
  let roles := arr policy "role"
  if nat? policy "bar_q" != some bookBarQ || roles.size != 3 ||
      !(#["opus", "astra", "neon"].all fun n => (roles.filter fun r => str r "name" == n).size == 1) ||
      !(roles.all fun r => required r #["ruling"] && !(arr r "approved_models").isEmpty &&
        (arr r "approved_models").all (fun v => (valStr? v).any (fun s => !(trimStr s).isEmpty))) then
    return #[inputMalformed "policy/READERS.toml" s!"exactly three approved roles and bar_q={bookBarQ} required"]
  let mut fs := #[]
  for name in #["opus", "astra", "neon"] do
    if !(reports.any fun r => r.report.role? == some name) then fs := fs.push (finding "absent" [name])
  for gr in reports do
    let r := gr.report
    let name := r.role?.getD "unknown"
    let roleAnchor := if #["opus", "astra", "neon"].contains name then name else hashAnchor name
    let rp := roles.find? fun p => str p "name" == name
    if rp.isNone then fs := fs.push (finding "unknown_role" [hashAnchor name])
    if (reports.filter fun x => x.report.role? == r.role?).size > 1 then fs := fs.push (finding "duplicate_role" [roleAnchor])
    if r.family? != r.role? || r.family?.isNone then fs := fs.push (finding "family_mismatch" [roleAnchor])
    if !(arr (rp.getD .null) "approved_models").any (fun v => valStr? v == r.model?) then
      fs := fs.push (finding "unapproved_model" [roleAnchor])
    if r.scope? != some "book:I" then fs := fs.push (finding "scope_not_whole_book" [roleAnchor])
    if bool? r.document "complete" != some true then fs := fs.push (finding "incomplete" [roleAnchor])
    if (valField? r.document "sample").isSome then fs := fs.push (finding "sampled" [roleAnchor])
    if r.treeSha != some sha then fs := fs.push (finding "other_bytes" [roleAnchor])
    if !(r.totalQ.any (· ≥ bookBarQ)) then fs := fs.push (finding "below_bar" [roleAnchor])
    if r.treeSha.isNone || !(r.treeSha.any isHexLower64) then fs := fs.push (finding "grade_unbound" ["evidence/" ++ gr.path])
    else if r.treeSha != some sha then fs := fs.push (finding "grade_stale" ["evidence/" ++ gr.path])
  return fs

/-- Shared stable gap identity: content only; position is used solely for reviewed disposition references. -/
def gapIdentity (item place claim : String) : String := hashAnchor (item ++ "|" ++ placeIdentity place ++ "|" ++ claim)

def gapAnchor (g : OpenGap) : String := gapIdentity g.item g.where_ g.what

def pairAnchor (a b : String) : String := if a < b then a else b

def scheduleDiff (compiled file : Array RubricItem) : Array String := Id.run do
  let mut out := #[]
  for c in compiled do
    let ms := file.filter (·.id == c.id)
    if ms.size != 1 || !(ms.any fun f => f.part == c.part && f.minStepQ == c.minStepQ && f.capQ == c.capQ && f.standing == c.standing) then
      out := out.push c.id
  for f in file do
    if !(compiled.any (·.id == f.id)) then out := out.push f.id
  return out

def policyPointsQ? (d : Base.Value) (key : String) : Option Nat := do
  match ← valField? d key with
  | .int n => if 0 ≤ n && n ≤ 1000 then some (n.toNat * 4) else none
  | .float f =>
    let q := (f * 4).toUInt64.toNat
    if 0 ≤ f && q ≤ 4000 && Float.ofNat q == f * 4 then some q else none
  | _ => none

def parseSchedule (anchor : String) (doc : Base.Value) : Except Finding (Array RubricItem) := do
  let xs ← rows anchor doc "item"
  let mut out := #[]
  for x in xs do
    let some part := nat? x "part" | throw (inputMalformed anchor "item.part")
    let some step := ((nat? x "min_step_q").orElse (fun _ => policyPointsQ? x "step")) | throw (inputMalformed anchor "item.min_step_q")
    let some cap := ((nat? x "cap_q").orElse (fun _ => policyPointsQ? x "cap")) | throw (inputMalformed anchor "item.cap_q")
    let some standing := bool? x "standing" | throw (inputMalformed anchor "item.standing")
    if (str x "id").isEmpty || step == 0 then throw (inputMalformed anchor "item.id/step")
    out := out.push ⟨str x "id", part, step, cap, standing⟩
  return out

/-- A-72: compare every field of the approved schedule and every actual selected read's two pins. -/
def rubricAuthority (inp : CoreIn) : IO CoreOut := do
  let vsDoc ← match ← policyDoc inp "RUBRICS.toml" with
    | .error e => return .ofFindings #[e]
    | .ok d => pure d
  let vs ← match rows "policy/RUBRICS.toml" vsDoc "version" with
    | .error e => return .ofFindings #[e]
    | .ok xs => pure xs
  let sd ← match ← policyDoc inp "RUBRIC-SCHEDULE.toml" with
    | .error e => return .ofFindings #[e]
    | .ok d => pure d
  let schedule ← match parseSchedule "policy/RUBRIC-SCHEDULE.toml" sd with
    | .error e => return .ofFindings #[e]
    | .ok xs => pure xs
  let mut fs := #[]
  let mut names : Array String := #[]
  for v in vs do
    let name := str v "name"
    if (trimStr name).isEmpty || names.contains name || !(#["gate", "book", "prompt"].contains (str v "rubric")) ||
        !(#["v1", "after-book-I-tag"].contains (str v "phase")) || (bool? v "frozen").isNone ||
        ((valField? v "file").isSome && (valFieldStr? v "file").isNone) then
      return .ofFindings #[inputMalformed "policy/RUBRICS.toml" "version shape or duplicate name"]
    names := names.push name
    -- Version names can end in digits; the version's text identity is tagged, never repaired after key lint.
    let va := hashAnchor name
    if !isHexLower64 (str v "sha256") then fs := fs.push (finding "prefix_only" [va])
    if !required v #["approved_by"] || (parseRfc3339 (str v "approved_at")).isNone then fs := fs.push (finding "no_approval" [va])
    if bool? v "frozen" == some true && !(str v "file").isEmpty then
      let file := str v "file"
      if !relativePath file then return .ofFindings #[inputMalformed "policy/RUBRICS.toml" "noncanonical rubric path"]
      let content ← if file.startsWith "evidence/" then readEvidence inp (String.ofList (file.toList.drop 9))
        else if file.startsWith "policy/" then readPolicy inp (String.ofList (file.toList.drop 7))
        else if file.startsWith "reads/" then readEvidence inp file
        else readStrict inp.tree file (treeAnchor file)
      let actual ← match content with
        | .error e => return .ofFindings #[e]
        | .ok t => pure t
      if Base.Sha256.digest actual.toUTF8 != str v "sha256" then fs := fs.push (finding "frozen_edited" [va])
  let books := vs.filter fun v => str v "rubric" == "book" && str v "phase" == inp.release && str v "sha256" == str sd "rubric_sha256"
  if books.isEmpty then fs := fs.push (finding "schedule" ["rubric"])
  for id in scheduleDiff rubricSchedule schedule do fs := fs.push (finding "schedule" [hashAnchor id])
  let reports ← match ← loadGateReports inp with
    | .error e => return .ofFindings (fs.push e)
    | .ok xs => pure xs
  for gr in reports do
    if !gr.report.errors.isEmpty then
      return .ofFindings (fs.push (inputMalformed ("evidence/" ++ gr.path) "report parse failure"))
  let unitText ← match ← readEvidence inp "reads/UNITS.tsv" with
    | .error e => return .ofFindings (fs.push e)
    | .ok t => pure t
  let unitLines := splitNonEmptyLines unitText
  if unitLines.isEmpty || unitLines[0]! != "unit\tread_set_digest\tclaude\tastra" then
    return .ofFindings (fs.push (inputMalformed "evidence/reads/UNITS.tsv" "unit inventory header"))
  let mut unitsSeen : Array String := #[]
  for line in unitLines.toList.drop 1 do
    let [uid, dig, c, a] := line.splitOn "\t" | return .ofFindings (fs.push (inputMalformed "evidence/reads/UNITS.tsv" "unit inventory row"))
    if !isHexLower64 dig || c.isEmpty || a.isEmpty || unitsSeen.contains uid || !(inp.units.any (·.short == uid)) then
      return .ofFindings (fs.push (inputMalformed "evidence/reads/UNITS.tsv" "unit inventory coverage"))
    unitsSeen := unitsSeen.push uid
  if unitsSeen.size != inp.units.size then return .ofFindings (fs.push (inputMalformed "evidence/reads/UNITS.tsv" "missing unit read"))
  let mut reads := reports.map fun r => ("evidence/" ++ r.path, r.manifest)
  for u in inp.units do
    for family in #["claude", "astra"] do
      let rel := s!"reads/gates/{family}/{u.short}.binding.toml"
      let d ← match ← evidenceDoc inp rel with
        | .error e => return .ofFindings (fs.push e)
        | .ok d => pure d
      reads := reads.push ("evidence/" ++ rel, d)
  for (path, d) in reads do
    let some start := parseRfc3339 (str d "started_at")
      | return .ofFindings (fs.push (inputMalformed path "started_at must be RFC3339"))
    for (key, kind) in #[("rubric_sha256", if path.endsWith ".binding.toml" then "gate" else "book"), ("prompt_sha256", "prompt")] do
      let dig := str d key
      if dig.isEmpty then fs := fs.push (finding "unbound" [path])
      let hits := vs.filter fun v => str v "sha256" == dig && isHexLower64 dig && str v "rubric" == kind
      if hits.isEmpty then fs := fs.push (finding "unapproved" [path])
      else
        let active := hits.filter fun v => str v "phase" == inp.release
        if active.isEmpty then fs := fs.push (finding "wrong_phase" [path])
        else if !(active.any fun v => (parseRfc3339 (str v "approved_at")).any (fun approved => approved.le start)) then
          fs := fs.push (finding "before_approval" [path])
  return .ofFindings fs

/-- A-75 canonical anchors. Citation keys remain opaque strings, including every byte of the first key. -/
def canonicalDepartures (doc : Base.Value) (anchor : String) : Except Finding (Array String) := do
  let some route := valField? doc "route" | throw (inputMalformed anchor "missing route")
  if !(#["euclid", "modified"].contains (str route "kind")) then throw (inputMalformed anchor "route.kind")
  let mut out : Array String := #[]
  let ps := arr doc "passage"
  if (valField? doc "passage").isSome && (valField? doc "passage" >>= valList?).isNone then
    throw (inputMalformed anchor "passage must be an array")
  for p in ps do
    if str p "kind" == "different" then
      let anchorText := str p "at"
      if (trimStr anchorText).isEmpty || out.contains anchorText then throw (inputMalformed anchor "empty/duplicate different passage anchor")
      out := out.push anchorText
  if !(ps.all fun p => (valDict? p).isSome && required p #["kind", "at"]) then throw (inputMalformed anchor "malformed passage")
  let mut citationAnchors : Array String := #[]
  if (valField? route "citation_departures").isSome && (valField? route "citation_departures" >>= valList?).isNone then
    throw (inputMalformed anchor "citation_departures must be an array")
  for c in arr route "citation_departures" do
    let ks := arr c "keys"
    if ks.isEmpty || !(ks.all fun k => (valStr? k).any (fun s => !(trimStr s).isEmpty)) || !required c #["reason"] then
      throw (inputMalformed anchor "citation departure keys/reason")
    if (valField? c "passage").isSome then
      let link := str c "passage"
      if link.isEmpty || (ps.filter fun p => str p "kind" == "different" && str p "at" == link).size != 1 then
        throw (inputMalformed anchor "unresolved citation passage link")
    else
      let anchorText := (valStr? ks[0]!).getD ""
      if out.contains anchorText || citationAnchors.contains anchorText then throw (inputMalformed anchor "ambiguous citation anchor")
      citationAnchors := citationAnchors.push anchorText
      out := out.push anchorText
  return out

def departureCharges (inp : CoreIn) (u : BookIUnit) : IO CoreOut := do
  let rel := s!"review/I/{pad2 u.num}.toml"
  let t ← match ← readStrict inp.tree rel rel with
    | .error e => return .ofFindings #[e]
    | .ok t => pure t
  if (trimStr t).isEmpty then return .ofFindings #[inputEmpty rel "empty record"]
  let doc ← match parseTomlStrict rel t with
    | .error e => return .ofFindings #[e]
    | .ok d => pure d
  let deps ← match canonicalDepartures doc rel with
    | .error e => return .ofFindings #[e]
    | .ok xs => pure xs
  let mut fs := #[]
  for fam in #["claude", "astra"] do
    let path := s!"reads/gates/{fam}/{u.short}.json"
    let txt ← match ← readEvidence inp path with
      | .error e => return .ofFindings (fs.push e)
      | .ok t => pure t
    let gate ← match parseStrictDocument txt with
      | .error _ => return .ofFindings (fs.push (inputMalformed ("evidence/" ++ path) "invalid gate JSON"))
      | .ok d => pure d
    let some findings := valField? gate "findings" | return .ofFindings (fs.push (inputMalformed ("evidence/" ++ path) "missing findings"))
    let mut charged : Array String := #[]
    let mut ids : Array String := #[]
    for severity in #["material", "minor"] do
      let xs ← match rows ("evidence/" ++ path) findings severity true with
        | .error e => return .ofFindings (fs.push e)
        | .ok xs => pure xs
      for x in xs do
        if !required x #["id", "kind", "at"] || (nat? x "points").isNone || ids.contains (str x "id") then
          return .ofFindings (fs.push (inputMalformed ("evidence/" ++ path) "finding requires unique id, kind, at and integer points"))
        ids := ids.push (str x "id")
        if str x "kind" != "departure" then continue
        let anchorText := str x "at"
        if charged.contains anchorText then fs := fs.push (finding "departure_duplicate" [fam, hashAnchor anchorText])
        charged := charged.push anchorText
        if !deps.contains anchorText then fs := fs.push (finding "departure_unknown" [fam, hashAnchor anchorText])
        if severity != "minor" || nat? x "points" != some 1 then fs := fs.push (finding "departure_rate" [fam, hashAnchor anchorText])
    for anchorText in deps do
      if !charged.contains anchorText then fs := fs.push (finding "departure_omitted" [fam, hashAnchor anchorText])
  return .ofFindings fs

def versionParts? (s : String) : Option (List Nat) := do
  let ns ← (s.splitOn ".").mapM String.toNat?
  if ns.isEmpty || ns.length > 4 || ns.any (· > 1000) then none else some ns

/-- Whole-book schedule remains one compiled source; both policy forms must agree field for field. -/
def scoreSchedule (inp : CoreIn) (reports : Array GateReport) : IO CoreOut := do
  let auth ← match ← inp.authority with
    | .error e => return .ofFindings #[e]
    | .ok a => pure a
  let doc ← match ← policyDoc inp "RUBRIC.toml" with
    | .error e => return .ofFindings #[e]
    | .ok d => pure d
  let schedule ← match parseSchedule "policy/RUBRIC.toml" doc with
    | .error e => return .ofFindings #[e]
    | .ok xs => pure xs
  let version := str doc "version"
  let some currentVersion := versionParts? version | return .ofFindings #[inputMalformed "policy/RUBRIC.toml" "invalid rubric version"]
  let pinDoc ← match ← policyDoc inp "RUBRIC-SCHEDULE.toml" with
    | .error e => return .ofFindings #[e]
    | .ok d => pure d
  let pinnedSchedule ← match parseSchedule "policy/RUBRIC-SCHEDULE.toml" pinDoc with
    | .error e => return .ofFindings #[e]
    | .ok xs => pure xs
  let rubricPin := str pinDoc "rubric_sha256"
  if !isHexLower64 rubricPin then return .ofFindings #[inputMalformed "policy/RUBRIC-SCHEDULE.toml" "missing full rubric identity"]
  let mut fs := #[]
  if !(scheduleDiff rubricSchedule schedule).isEmpty || !(scheduleDiff rubricSchedule pinnedSchedule).isEmpty then fs := fs.push (finding "schedule_split")
  if (valField? doc "adopted").isSome && (valField? doc "adopted" >>= valList?).isNone then
    return .ofFindings #[inputMalformed "policy/RUBRIC.toml" "adopted must be an array of tables"]
  for a in arr doc "adopted" do
    if !required a #["id", "version", "ruling"] then return .ofFindings #[inputMalformed "policy/RUBRIC.toml" "invalid adopted row"]
    if (auth.grants ("rubric:" ++ str a "version")).contains (str a "ruling") && !(schedule.any (·.id == str a "id")) then
      fs := fs.push (finding "adopted_absent" [hashAnchor (str a "id")])
  for gr in reports do
    let d := gr.report.document
    let path := "evidence/" ++ gr.path
    -- The prompt's final block need not repeat the version: the pre-read full digest already identifies current bytes.
    let reportVersion := if (valField? d "rubric_version").isNone && str gr.manifest "rubric_sha256" == rubricPin then version else str d "rubric_version"
    let oldVersion := versionParts? reportVersion
    if reportVersion != version && !(oldVersion.any (fun v => compare v currentVersion == .lt) && str d "scored_under" == reportVersion) then
      fs := fs.push (finding "unreconciled" [path])
    if reportVersion.isEmpty then fs := fs.push (finding "unreconciled" [path])
    for x in arr d "items" do
      if isNewItemId (str x "item") && !required x #["reason", "evidence", "what"] then
        fs := fs.push (finding "new_without_reason" [path, hashAnchor (str x "what")])
    for x in arr d "proposed_items" do
      if !required x #["why_no_item", "evidence"] then
        fs := fs.push (finding "new_without_reason" [path, hashAnchor (str x "id")])
    -- The strict scorer checks exact quarter arithmetic, cap and step; preserve a semantic key for rate errors.
    for e in gr.report.errors do
      if containsSub e "out of range" || containsSub e "invalid step" || containsSub e "invalid points" then
        fs := fs.push (finding "rate" [path])
  return .ofFindings fs

/-- Three complete, unsampled roles, their final prompt blocks, schedule and the common anonymous grade binding. -/
def bookScore (inp : CoreIn) : IO CoreOut := do
  let reports ← match ← loadGateReports inp with
    | .error e => return .ofFindings #[e]
    | .ok xs => pure xs
  let schedule ← scoreSchedule inp reports
  let pol ← match ← policyDoc inp "READERS.toml" with
    | .error e => return schedule ++ .ofFindings #[e]
    | .ok d => pure d
  let inventory ← match ← readCopyInventory inp with
    | .error e => return schedule ++ .ofFindings #[e]
    | .ok xs => pure xs
  let sha := inventorySha inventory
  let comparison ← compareReadCopy inp inventory
  let mut fs := checkReaderRoles pol sha reports
  let mut raw : Array String := #[]
  let mut json : Array String := #[]
  for gr in reports do
    -- I1 step 32: a new item without its reason, evidence or what is new_without_reason (scoreSchedule) alone; the
    -- parser's same complaint is not a second, input finding (Astra's E1 fix 01 rejects a route plant failing on a
    -- prerequisite beside its key). Any other parse error stays input_malformed.
    let errs := gr.report.errors.filter fun e =>
      !(#["reason", "evidence", "what"].any fun fld => e.endsWith s!": new item missing {fld}")
    if !errs.isEmpty then fs := fs.push (inputMalformed ("evidence/" ++ gr.path) (String.intercalate "; " errs.toList))
    if raw.contains gr.report.rawSha || json.contains gr.report.jsonSha then fs := fs.push (finding "duplicate_report" ["evidence/" ++ gr.path])
    raw := raw.push gr.report.rawSha
    json := json.push gr.report.jsonSha
  return schedule ++ comparison ++ .ofFindings fs

private def dispositionValid (inp : CoreIn) (d : Base.Value) : IO (Except Finding Bool) := do
  if !required d #["gap", "kind", "reviewer"] then return .ok false
  if str d "kind" == "deferred" then
    let parts := (str d "ruling").splitOn "."
    let first := parts.headD ""
    return .ok (first.startsWith "R" && first.length ≥ 4 && (String.ofList (first.toList.drop 1)).toList.all Char.isDigit && parts.length ≤ 2 && (parts.drop 1).all (fun p => !p.isEmpty && p.toList.all Char.isDigit))
  if str d "kind" == "dismissed" then
    if bool? d "confirmed" != some false || !isHexLower64 (str d "report_sha256") then return .ok false
    let [path, sha] := (str d "evidence").splitOn "@" | return .ok false
    if !relativePath path || !isHexLower64 sha then return .ok false
    let evidence ← match ← readEvidence inp path with
      | .error e => return .error e
      | .ok text => pure text
    return .ok (Base.Sha256.digest evidence.toUTF8 == sha)
  if str d "kind" != "fixed" then return .ok false
  let [bp, bs] := (str d "before").splitOn "@" | return .ok false
  let [ap, ash] := (str d "after").splitOn "@" | return .ok false
  if !relativePath bp || !relativePath ap || !isHexLower64 bs || !isHexLower64 ash || bs == ash then return .ok false
  let before ← match ← readEvidence inp bp with
    | .error e => return .error e
    | .ok t => pure t
  let after ← match ← readStrict inp.tree ap (treeAnchor ap) with
    | .error e => return .error e
    | .ok t => pure t
  if Base.Sha256.digest after.toUTF8 != ash then return .error (finding "disposition_invalid" [treeAnchor ap, hashAnchor after])
  return .ok (Base.Sha256.digest before.toUTF8 == bs)

/-- Non-excluded gaps need reviewed closure or an evidenced singleton dismissal.
Closed and item-1 gaps always need a disposition. Dismissals never close shared gaps;
equivalence decisions must be Astra's. -/
def consensusGaps (inp : CoreIn) : IO CoreOut := do
  let reports ← match ← loadGateReports inp with
    | .error e => return .ofFindings #[e]
    | .ok xs => pure xs
  let policy ← match ← policyDoc inp "GAP-POLICY.toml" with
    | .error e => return .ofFindings #[e]
    | .ok d => pure d
  let eqDoc ← match ← policyDoc inp "gap-equivalence.toml" with
    | .error e => return .ofFindings #[e]
    | .ok d => pure d
  let pairs ← match rows "policy/gap-equivalence.toml" eqDoc "pair" true with
    | .error e => return .ofFindings #[e]
    | .ok xs => pure xs
  let dispDoc ← match ← evidenceDoc inp "wholebook/I/dispositions.toml" with
    | .error e => return .ofFindings #[e]
    | .ok d => pure d
  let ds ← match rows "evidence/wholebook/I/dispositions.toml" dispDoc "disposition" true with
    | .error e => return .ofFindings #[e]
    | .ok xs => pure xs
  let sd ← match ← policyDoc inp "RUBRIC-SCHEDULE.toml" with
    | .error e => return .ofFindings #[e]
    | .ok d => pure d
  let schedule ← match parseSchedule "policy/RUBRIC-SCHEDULE.toml" sd with
    | .error e => return .ofFindings #[e]
    | .ok xs => pure xs
  if !(scheduleDiff rubricSchedule schedule).isEmpty then return .ofFindings #[finding "schedule_split"]
  let names := (arr policy "required_readers").filterMap valStr?
  if names.size != 3 || (arr policy "required_readers").size != names.size || (bool? policy "standing_excluded").isNone then
    return .ofFindings #[inputMalformed "policy/GAP-POLICY.toml" "required_readers must name exactly the three selected roles or files"]
  let mut requiredRoles : Array String := #[]
  for name in names do
    let selected := reports.filter fun gr => gr.report.role? == some name || gr.path == name || (System.FilePath.mk gr.path).fileName == some name
    if selected.size != 1 || requiredRoles.contains (str selected[0]!.launch "role") then
      return .ofFindings #[inputMalformed "policy/GAP-POLICY.toml" "missing, ambiguous or duplicate required reader"]
    requiredRoles := requiredRoles.push (str selected[0]!.launch "role")
  if !(#["opus", "astra", "neon"].all requiredRoles.contains) then
    return .ofFindings #[inputMalformed "policy/GAP-POLICY.toml" "required reader coverage"]
  let mut fs := #[]
  let mut gaps : Array (String × OpenGap × Bool) := #[]
  let mut dismissed : Array String := #[]
  for name in requiredRoles do
    let hits := reports.filter fun r => r.report.role? == some name
    if hits.size != 1 then fs := fs.push (finding "reader_missing" [name])
  for gr in reports do
    if !gr.report.errors.isEmpty then return .ofFindings #[inputMalformed ("evidence/" ++ gr.path) "report parse failure"]
    for i in [:gr.report.gaps.size] do
      let g := gr.report.gaps[i]!
      let relBook := if gr.path.startsWith "reads/book/" then String.ofList (gr.path.toList.drop 11) else gr.path
      let stem := (relBook.dropEnd 3).toString
      let id := stem ++ "#" ++ toString (i + 1)
      let dispositions := ds.filter fun d => str d "gap" == id
      let mut valid := false
      if !dispositions.isEmpty then
        if dispositions.size == 1 then
          match ← dispositionValid inp dispositions[0]! with
          | .ok v => valid := v && (str dispositions[0]! "kind" != "dismissed" ||
              str dispositions[0]! "report_sha256" == gr.report.rawSha)
          | .error e => fs := fs.push e
        if !valid then fs := fs.push (finding "disposition_invalid" [gapAnchor g])
        else if str dispositions[0]! "kind" == "dismissed" then
          dismissed := dismissed.push id
          valid := false
      if (g.state == "closed" || g.item == "1") && !valid && !dismissed.contains id then
        fs := fs.push (finding "closed_without_disposition" [gapAnchor g])
      gaps := gaps.push (id, g, valid)
  for d in ds do
    if !(gaps.any fun x => x.1 == str d "gap") then
      return .ofFindings (fs.push (inputMalformed "evidence/wholebook/I/dispositions.toml" "unresolved gap reference"))
  for p in pairs do
    if !required p #["a", "b", "reviewer"] || str p "reviewer" != "astra" || (bool? p "same").isNone ||
        !(gaps.any fun g => g.1 == str p "a") || !(gaps.any fun g => g.1 == str p "b") then
      return .ofFindings #[inputMalformed "policy/gap-equivalence.toml" "invalid reviewed pair"]
  for (id, g, resolved) in gaps do
    let shared := gaps.any fun (otherId, other, _) =>
      other.reader != g.reader && samePlace other.where_ g.where_ &&
        (other.item == g.item || pairs.any fun p =>
          ((str p "a" == id && str p "b" == otherId) ||
           (str p "b" == id && str p "a" == otherId)) && bool? p "same" == some true)
    if shared && dismissed.contains id then
      fs := fs.push (finding "disposition_invalid" [gapAnchor g] "a shared gap cannot be dismissed as a singleton")
    let excluded := g.standing && bool? policy "standing_excluded" == some true && str policy "authority" == "R560.2"
    -- Closed and item-1 gaps already have their specific missing-disposition finding.
    if !shared && !excluded && !resolved && !dismissed.contains id &&
        g.state != "closed" && g.item != "1" then
      fs := fs.push (finding "disposition_invalid" [gapAnchor g] "singleton needs reviewed closure or an evidenced dismissal")
  for i in [:gaps.size] do
    for j in [i+1:gaps.size] do
      let (ai, a, ac) := gaps[i]!
      let (bi, b, bc) := gaps[j]!
      if a.reader == b.reader || !samePlace a.where_ b.where_ then continue
      let ps := pairs.filter fun p => (str p "a" == ai && str p "b" == bi) || (str p "a" == bi && str p "b" == ai)
      if ps.size > 1 then return .ofFindings #[inputMalformed "policy/gap-equivalence.toml" "duplicate classification"]
      if a.item != b.item && ps.isEmpty then
        fs := fs.push (finding "unclassified_pair" (if gapAnchor a < gapAnchor b then [gapAnchor a, gapAnchor b] else [gapAnchor b, gapAnchor a]))
        continue
      if a.item != b.item && bool? ps[0]! "same" != some true then continue
      if ac || bc then continue
      let standing := a.item == b.item && (schedule.find? (·.id == a.item)).any (·.standing)
      let excluded := standing && bool? policy "standing_excluded" == some true
      if excluded && str policy "authority" == "R560.2" then continue
      if excluded then fs := fs.push (finding "standing_unauthorized" [hashAnchor a.item])
      -- Canonical content anchor, independent of gap and report order.
      let aa := gapAnchor a; let ba := gapAnchor b
      fs := fs.push (finding "open_shared" [if aa < ba then aa else ba])
  return .ofFindings fs

private def route (check plant target key : String) : RouteDecl :=
  {check, clean := "testdata/chain/X09/clean", plant := "testdata/chain/X09/" ++ plant, target, key}
private def plant (check fixture target key : String) : PlantDecl :=
  {check, fixture := "testdata/chain/X09/" ++ fixture, target, key}

def control : Control := {
  id := "X09", family := "edition", scope := "book"
  control := "Whole-book approved reads, schedule, canonical departure charges and consensus gaps"
  redWhen := "missing, incomplete or sampled role, stale binding, unapproved rubric, wrong charge or open consensus gap"
  upstream := "book, gate reads, rubric, evidence, policy, evaluation", release := "v1"
  -- B-65 left this list (lane relfolds, gofaster8; RELGATE X20): its registry fold_into is E19 E20, and X10 refuses a
  -- fold claimed by a control its fold_into does not name. The book grade's binding stays a check here (`book_score`:
  -- `grade_unbound`, `grade_stale`), the half E19's note gives X09; B-65's claim is E19's or E20's (lane e19route).
  folds := #["A-72", "A-75", "A-77", "A-78"]
  edges := #[
    {id := "rubric_authority", fromPats := #["policy", "evidence", "evaluation"], toPat := "rubric", check := "rubric_authority", status := .built, order := 700},
    {id := "departure_charges", fromPats := #["read:u:claude", "read:u:astra", "record:u", "policy", "evaluation"], toPat := "clear:u", check := "departure_charges", status := .built, order := 710},
    {id := "book_score", fromPats := #["book:I", "evidence", "policy", "evaluation", "rubric", "readfolder:I"], toPat := "wholebook:I", check := "book_score", status := .built, order := 720},
    {id := "consensus_gaps", fromPats := #["readfolder:I", "rubric", "evidence", "policy", "book:I"], toPat := "wholebook:I", check := "consensus_gaps", status := .built, order := 730}
  ]
  routes := #[
    route "rubric_authority" "plant-frozen-edit" "rubric" ("frozen_edited:" ++ hashAnchor "gate-frozen"),
    route "departure_charges" "plant-omitted" "clear:I.1" ("departure_omitted:astra:" ++ hashAnchor "Carry a construction cleanly."),
    route "book_score" "plant-missing-role" "wholebook:I" "absent:neon",
    route "book_score" "plant-incomplete" "wholebook:I" "incomplete:astra",
    route "book_score" "plant-sampled" "wholebook:I" "sampled:astra",
    route "book_score" "plant-new" "wholebook:I" ("new_without_reason:evidence/reads/book/astra.md:" ++ hashAnchor "x"),
    route "book_score" "plant-other-bytes" "wholebook:I" "grade_stale:evidence/reads/book/astra.md",
    route "consensus_gaps" "plant-standing-unquoted" "wholebook:I" ("open_shared:" ++ gapIdentity "2.1" "book/I/01.md" "Standing departure")
  ]
  plants := #[
    plant "book_score" "plant-new-n" "wholebook:I" ("new_without_reason:evidence/reads/book/astra.md:" ++ hashAnchor "y"),
    plant "book_score" "plant-proposed-no-reason" "wholebook:I" ("new_without_reason:evidence/reads/book/astra.md:" ++ hashAnchor "new-1"),
    plant "departure_charges" "plant-numeric-hash" "clear:I.1" ("departure_omitted:astra:" ++ hashAnchor "W04 decimal anchor 61"),
    plant "consensus_gaps" "plant-capture-reordered" "wholebook:I" (mkKey "unclassified_pair" ((#[gapIdentity "2.1" "book/I/01.md" "Standing departure", gapIdentity "3.3" "book/I/01.md" "Standing departure"].qsort (· < ·)).toList)),
    plant "book_score" "plant-no-policy" "wholebook:I" "input_missing:--policy",
    plant "book_score" "plant-scope" "wholebook:I" "scope_not_whole_book:astra",
    plant "book_score" "plant-no-model" "wholebook:I" "unapproved_model:astra",
    plant "departure_charges" "plant-malformed-gate" "clear:I.1" "input_malformed:evidence/reads/gates/astra/I.1.json",
    plant "departure_charges" "plant-record-empty" "clear:I.1" "input_empty:review/I/01.toml",
    plant "departure_charges" "plant-record-unreadable" "clear:I.1" "input_unreadable:review/I/01.toml",
    plant "departure_charges" "plant-record-keys-empty" "clear:I.1" "input_malformed:review/I/01.toml",
    plant "book_score" "plant-schedule-split" "wholebook:I" "schedule_split",
    plant "book_score" "plant-policy-empty" "wholebook:I" "input_empty:policy/RUBRIC.toml",
    plant "book_score" "plant-policy-unreadable" "wholebook:I" "input_unreadable:policy/RUBRIC.toml",
    plant "book_score" "plant-policy-malformed" "wholebook:I" "input_malformed:policy/RUBRIC.toml",
    plant "rubric_authority" "plant-wrong-phase" "rubric" "wrong_phase:evidence/reads/book/astra.md",
    plant "rubric_authority" "plant-no-approval" "rubric" ("no_approval:" ++ hashAnchor "gate-frozen"),
    plant "book_score" "plant-adopted" "wholebook:I" ("adopted_absent:" ++ hashAnchor "NewApprovedItem"),
    plant "book_score" "plant-unreconciled" "wholebook:I" "unreconciled:evidence/reads/book/astra.md",
    plant "consensus_gaps" "plant-reitemized-same" "wholebook:I" ("open_shared:" ++ pairAnchor (gapIdentity "2.1" "book/I/01.md" "Standing departure") (gapIdentity "3.3" "book/I/01.md" "Standing departure")),
    plant "consensus_gaps" "plant-disposition-invalid" "wholebook:I" ("disposition_invalid:" ++ gapIdentity "3.5" "reading/I/01.md" "Fixed inference"),
    plant "book_score" "plant-authority-schema" "wholebook:I" "input_malformed:policy/AUTHORITY.toml",
    plant "book_score" "plant-no-at" "wholebook:I" "input_missing:--at",
    plant "book_score" "plant-no-evidence" "wholebook:I" "input_missing:--evidence",
    plant "book_score" "plant-missing-report" "wholebook:I" "input_missing:evidence/reads/book/astra.md",
    plant "book_score" "plant-empty-report" "wholebook:I" "input_empty:evidence/reads/book/astra.md",
    plant "book_score" "plant-unreadable-report" "wholebook:I" "input_unreadable:evidence/reads/book/astra.md",
    plant "book_score" "plant-family" "wholebook:I" "family_mismatch:astra",
    plant "book_score" "plant-low" "wholebook:I" "below_bar:neon",
    plant "book_score" "plant-model" "wholebook:I" "unapproved_model:opus",
    plant "book_score" "plant-other-bytes" "wholebook:I" "other_bytes:astra",
    plant "book_score" "plant-named-copy" "wholebook:I" "other_bytes:neon",
    plant "book_score" "plant-grade-unbound" "wholebook:I" "grade_unbound:evidence/reads/book/astra.md",
    plant "book_score" "plant-policy-changed" "wholebook:I" "read_copy_policy_changed",
    plant "book_score" "plant-no-read-copy" "wholebook:I" "input_missing:policy/READ-COPY.toml",
    plant "book_score" "plant-manifest" "wholebook:I" "read_manifest_mismatch:evidence/reads/book/astra.md",
    plant "rubric_authority" "plant-prefix" "rubric" ("prefix_only:" ++ hashAnchor "gate-frozen"),
    plant "rubric_authority" "plant-early" "rubric" "before_approval:evidence/reads/book/astra.md",
    plant "rubric_authority" "plant-unapproved" "rubric" "unapproved:evidence/reads/book/astra.md",
    plant "departure_charges" "plant-rate" "clear:I.1" ("departure_rate:claude:" ++ hashAnchor "Carry a construction cleanly."),
    plant "departure_charges" "plant-duplicate" "clear:I.1" ("departure_duplicate:astra:" ++ hashAnchor "Carry a construction cleanly."),
    plant "departure_charges" "plant-citation-omitted" "clear:I.1" ("departure_omitted:claude:" ++ hashAnchor "extra:s1:Postulate1"),
    plant "departure_charges" "plant-linked-twice" "clear:I.1" ("departure_unknown:astra:" ++ hashAnchor "extra:s1:Postulate1"),
    plant "departure_charges" "plant-missing-link" "clear:I.1" "input_malformed:review/I/01.toml",
    plant "book_score" "plant-new" "wholebook:I" ("new_without_reason:evidence/reads/book/astra.md:" ++ hashAnchor "x"),
    plant "consensus_gaps" "plant-reitemized" "wholebook:I" (mkKey "unclassified_pair" ((#[gapIdentity "2.1" "book/I/01.md" "Standing departure", gapIdentity "3.3" "book/I/01.md" "Standing departure"].qsort (· < ·)).toList)),
    plant "consensus_gaps" "plant-self-closed" "wholebook:I" ("closed_without_disposition:" ++ gapIdentity "3.5" "book/I/01.md" "Unverified proof"),
    plant "departure_charges" "plant-record-missing" "clear:I.1" "input_missing:review/I/01.toml"
  ]
  -- A complete byte inventory is intentionally declared as a glob; its byte binding is tested by explicit corruption cases.
  inputs := #["tree/**", "RELEASE-NOTES.md", "review/I/NN.toml", "reading/I/NN.md", "--evidence:reads", "--evidence:wholebook/I", "--policy", "--at", "--release"]
  compared := #[{check := "book_score", input := "RELEASE-NOTES.md"}, {check := "book_score", input := "review/I/NN.toml"}, {check := "book_score", input := "reading/I/NN.md"}, {check := "consensus_gaps", input := "reading/I/NN.md"}]
  causes := #["incomplete", "sampled", "read_copy_changed", "read_copy_undefined", "read_copy_policy_changed", "read_manifest_mismatch", "absent", "unknown_role", "duplicate_role", "family_mismatch", "unapproved_model", "scope_not_whole_book", "other_bytes", "below_bar", "grade_unbound", "grade_stale", "duplicate_report", "prefix_only", "no_approval", "frozen_edited", "schedule", "unbound", "unapproved", "wrong_phase", "before_approval", "departure_duplicate", "departure_unknown", "departure_rate", "departure_omitted", "schedule_split", "adopted_absent", "unreconciled", "new_without_reason", "rate", "reader_missing", "disposition_invalid", "closed_without_disposition", "unclassified_pair", "standing_unauthorized", "open_shared"]
  cores := #[("rubric_authority", .global rubricAuthority), ("departure_charges", .unit departureCharges), ("book_score", .global bookScore), ("consensus_gaps", .global consensusGaps)]
}

end V1.Controls.X09

/-! ## Adapter -/
-- Tier file: All derives the four registered edge adapters from control.cores.
