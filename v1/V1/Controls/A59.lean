import V1.Controls.A53
import V1.Score
import V1.Cut

namespace V1.Controls.A59
open V1 V1.Chain V1.Controls V1.Controls.A76

structure ReadCopyPolicy where
  pre : String
  post : String
  placeholder : String
  sha : String
  deriving Inhabited

/-- R610.9 is the rule of the spec; this transformation makes no authority lookup. -/
def readCopyPolicy (inp : CoreIn) : IO (Except Finding ReadCopyPolicy) := do
  let txt ← match ← policyText inp "READ-COPY.toml" with
    | .error f => return .error f
    | .ok txt => pure txt
  let bad := inputMalformed "policy/READ-COPY.toml" "expected RELEASE-NOTES.md and nonempty single-line delimiters/placeholder"
  let v ← match parseTomlStr txt with
    | .error _ => return .error bad
    | .ok v => pure v
  let some path := valFieldStr? v "path" | return .error bad
  let some pre := valFieldStr? v "prefix" | return .error bad
  let some post := valFieldStr? v "suffix" | return .error bad
  let some placeholder := valFieldStr? v "placeholder" | return .error bad
  if path != "RELEASE-NOTES.md" || #[pre, post, placeholder].any (fun s => s.isEmpty || s.contains '\n' || s.contains '\r') then
    return .error bad
  return .ok { pre, post, placeholder, sha := digest txt.toUTF8 }

/-- Change just the delimited name span in exactly one line. Captured folders never call this. -/
def anonymousText (p : ReadCopyPolicy) (txt : String) : Except Finding String := do
  let bad := inputMalformed "RELEASE-NOTES.md" "read-copy delimiters do not identify exactly one name span"
  let mut lines := (txt.splitOn "\n").toArray
  let mut count := 0
  for i in [:lines.size] do
    let raw := lines[i]!
    let cr := raw.endsWith "\r"
    let line := if cr then String.ofList (raw.toList.dropLast) else raw
    if line.startsWith p.pre && line.endsWith p.post then
      if (line.splitOn p.pre).length != 2 || (line.splitOn p.post).length != 2 || line.length <= p.pre.length + p.post.length then throw bad
      lines := lines.set! i (p.pre ++ p.placeholder ++ p.post ++ if cr then "\r" else "")
      count := count + 1
  if count != 1 then throw bad
  return String.intercalate "\n" lines.toList

/-- Same sorted byte manifest as treeSha256, excluding fixture outside inputs in fixture mode.
    Reads in memory; never writes or builds in the candidate. The files are enumerated and read below the tree's real
    path, so the root itself may be reached through an alias (`/tmp`, a linked home) while a link below it stays
    refused, as `Core.readOutside` does (S5 review A-59 F2: `A76.readBytes` refuses every link above the root it is
    given). -/
def readCopySha (inp : CoreIn) (p : ReadCopyPolicy) : IO (Except Finding String) := do
  try
    let realTree ← IO.FS.realPath inp.tree
    let skips := defaultSkipDirs ++ (if inp.fixtureMode then [".v1-inputs"] else [])
    let entries ← walkTreeEntries realTree skips checkerRootSkipDirs
    for (rel, kind) in entries do
      if !canonicalRel rel then return .error (inputMalformed "tree_paths" "read-copy inventory contains a noncanonical filename")
      if kind != .file then return .error (inputUnreadable (fileAnchor rel) "nonregular file in read copy")
    let files ← walkRegularFiles realTree skips checkerRootSkipDirs
    if !files.contains "RELEASE-NOTES.md" then return .error (inputMissing "RELEASE-NOTES.md" "read-copy sign-off file absent")
    let mut manifest := ""
    for rel in files do
      if !canonicalRel rel then return .error (inputMalformed "tree_paths" "read-copy inventory contains a noncanonical filename")
      let bytes ← match ← readBytes realTree rel rel true with
        | .error f => return .error f
        | .ok b => pure b
      let bytes ← if rel == "RELEASE-NOTES.md" then do
          let some txt := String.fromUTF8? bytes | return .error (inputUnreadable rel "invalid UTF-8")
          match anonymousText p txt with
          | .error f => return .error f
          | .ok s => pure s.toUTF8
        else pure bytes
      manifest := manifest ++ digest bytes ++ "  " ++ rel ++ "\n"
    return .ok (digest manifest.toUTF8)
  catch _ => return .error (inputUnreadable "RELEASE-NOTES.md" "cannot enumerate/read candidate copy")

structure Launch where
  reader : String
  job : String
  role : String
  gate : Bool
  instant : Instant
  treeSha : String
  setSha : String
  policySha : String
  deriving Inhabited

def loadLaunches (inp : CoreIn) : IO (Except Finding (Array Launch)) := do
  let anchor := "evidence/reads/book/LAUNCH.tsv"
  let rows ← match ← evidenceText inp "reads/book/LAUNCH.tsv" with
    | .error f => return .error f
    | .ok txt => match table anchor txt #["reader", "job", "role", "gate", "launched_at", "tree_sha256", "read_set_digest", "read_copy_policy_sha256"] with
      | .error f => return .error f
      | .ok r => pure r
  let mut out := #[]
  let mut jobs : Array String := #[]
  for r in rows do
    let bad := inputMalformed anchor "invalid launch time, job, reader, gate or full digest"
    let some instant := parseRfc3339 r[4]! | return .error bad
    let ambiguousJob := jobs.contains r[1]! && !out.any (fun l => l.job == r[1]! && l.reader == r[0]!)
    if r[0]!.any (fun c => c.isWhitespace || c.toNat < 32 || c.toNat == 127) || !canonicalId r[1]! || ambiguousJob ||
        !(#["yes", "no"].contains r[3]!) || !(#[r[5]!, r[6]!, r[7]!].all isHexLower64) then return .error bad
    jobs := jobs.push r[1]!
    out := out.push {
      reader := r[0]!, job := r[1]!, role := r[2]!, gate := r[3]! == "yes",
      instant, treeSha := r[5]!, setSha := r[6]!, policySha := r[7]! }
  return .ok out

structure Clearance where
  treeSha : String
  completed : Instant
  units : Nat
  clear : Nat
  policySha : String
  deriving Inhabited

def loadClearance (inp : CoreIn) : IO (Except Finding Clearance) := do
  let anchor := "evidence/reads/units/CLEARANCE.toml"
  let txt ← match ← evidenceText inp "reads/units/CLEARANCE.toml" with
    | .error f => return .error f
    | .ok txt => pure txt
  let bad := inputMalformed anchor "invalid clearance fields, time or full digests"
  let v ← match parseTomlStr txt with | .error _ => return .error bad | .ok v => pure v
  let some treeSha := valFieldStr? v "tree_sha256" | return .error bad
  let some time := valFieldStr? v "completed_at" | return .error bad
  let some completed := parseRfc3339 time | return .error bad
  let some units := intField? v "units" | return .error bad
  let some clear := intField? v "clear" | return .error bad
  let some reads := valFieldStr? v "reads_sha256" | return .error bad
  let some checker := valFieldStr? v "v1_sha256" | return .error bad
  let some policySha := valFieldStr? v "read_copy_policy_sha256" | return .error bad
  if units < 0 || clear < 0 || clear > units || !(#[treeSha, reads, checker, policySha].all isHexLower64) then return .error bad
  return .ok { treeSha, completed, units := units.toNat, clear := clear.toNat, policySha }

structure BookReport where
  rel : String
  reader : String
  treeSha : String
  deriving Inhabited

/-- All outputs handed to the whole-book score gate, loaded through the real scoreFiles parser.
    Job identities come only from LAUNCH.tsv; never inferred from filenames or model names. -/
def loadBookReports (inp : CoreIn) : IO (Except Finding (Array BookReport)) := do
  let some root := inp.evidence? | return .error (inputMissing "--evidence" "no evidence packet")
  let files ← match ← evidenceFiles inp "reads/book" with | .error f => return .error f | .ok fs => pure fs
  -- A listed name becomes a key anchor: refuse a noncanonical name on its directory before any per-file key.
  -- This guard is A-59's own; listEvidence (W05's, and its twin) lists names as they are.
  if files.size > 20000 || files.any (fun f => !canonicalRel (String.ofList (f.toList.drop "evidence/".length))) then
    return .error (inputMalformed "evidence/reads/book" "noncanonical packet entry or more than 20000 entries")
  try
    let mut out := #[]
    for logical in files do
      let rel := String.ofList (logical.toList.drop "evidence/".length)
      let name := String.ofList (rel.toList.drop "reads/book/".length)
      if name.contains '/' then continue -- spec selection: reads/book/*.md, not archived subdirectories
      if !rel.endsWith ".md" then continue
      let txt ← match ← evidenceText inp rel with | .error f => return .error f | .ok s => pure s
      let v ← match A53.finalGate txt with
        | .error _ => return .error (inputMalformed ("evidence/" ++ rel) "invalid report final JSON")
        | .ok v => pure v
      -- The identity v1 score reads: `family` (the approved whole-book templates' field; they write no `reader`),
      -- else `reader`.
      let some reader := (valFieldStr? v "family").filter (!·.isEmpty) <|> valFieldStr? v "reader"
        | return .error (inputMalformed ("evidence/" ++ rel) "report has no reader identity (family or reader)")
      let some treeSha := valFieldStr? v "tree_sha256" | return .error (inputMalformed ("evidence/" ++ rel) "report has no tree digest")
      if reader.isEmpty || !isHexLower64 treeSha then return .error (inputMalformed ("evidence/" ++ rel) "bad report identity/tree digest")
      if out.any (·.reader == reader) then return .error (inputMalformed ("evidence/" ++ rel) "duplicate selected report identity")
      -- Use the real parser per report; cross-report tree disagreement is A-59's substantive
      -- report_tree_mismatch, rather than an opaque prerequisite hiding that exact key.
      -- Its verdict (the book bar, arithmetic, gaps) is the score gate's (X09 book_score), not this control's:
      -- only a report it cannot read is an input fault, so a failing score never hides A-59's own findings.
      let (result, _) ← scoreFiles #[root / rel]
      if result == .badInput then return .error (inputMalformed ("evidence/" ++ rel) "selected report unreadable by scoreFiles")
      out := out.push { rel, reader, treeSha }
    if out.isEmpty then return .error (inputEmpty "evidence/reads/book/" "no selected whole-book reports")
    return .ok out
  catch _ => return .error (inputUnreadable "evidence/reads/book/" "cannot load selected whole-book reports")

/-- Shared completed-read pin validator: clearance and every gate launch must pin exact policy bytes.
    E18's direct whole-book check also loads all three score-selected reports, so no stale capture can hide. -/
def readCopyPins (p : ReadCopyPolicy) (c : Clearance) (ls : Array Launch) : Array Finding := Id.run do
  let mut fs := #[]
  if c.policySha != p.sha then fs := fs.push { key := "read_copy_policy_changed:clearance", msg := "clearance policy pin changed" }
  for l in ls do
    if l.gate && l.policySha != p.sha then
      fs := fs.push { key := mkKey "read_copy_policy_changed" [if #["A-59", "E18"].contains l.reader then hashAnchor l.reader else identityAnchor l.reader], msg := "gate launch policy pin changed" }
  return fs

/-- L6 question 1: a no drops this function and plant-clearance-stale only. -/
def clearanceMatchesReadCopy (c : Clearance) (sha : String) : Array Finding :=
  if c.treeSha == sha then #[] else #[{ key := "stale:clearance", msg := "unit clearance names another read copy" }]

def core (inp : CoreIn) : IO CoreOut := do
  let p ← match ← readCopyPolicy inp with | .error f => return CoreOut.ofFindings #[f] | .ok p => pure p
  let sha ← match ← readCopySha inp p with | .error f => return CoreOut.ofFindings #[f] | .ok s => pure s
  let c ← match ← loadClearance inp with | .error f => return CoreOut.ofFindings #[f] | .ok c => pure c
  let ls ← match ← loadLaunches inp with | .error f => return CoreOut.ofFindings #[f] | .ok ls => pure ls
  let reports ← match ← loadBookReports inp with | .error f => return CoreOut.ofFindings #[f] | .ok rs => pure rs
  let mut fs := readCopyPins p c ls ++ clearanceMatchesReadCopy c sha
  let emit := fun cause anchor => ({ key := mkKey cause [anchor], msg := cause } : Finding)
  if c.units != inp.units.size || c.clear != c.units then fs := fs.push (emit "incomplete" "clearance")
  let gates := ls.filter (·.gate)
  if gates.isEmpty then fs := fs.push (emit "none" "launch")
  for l in ls do
    let a := if l.reader == "A-59" then hashAnchor l.reader else identityAnchor l.reader
    if (ls.filter (·.reader == l.reader)).size != 1 then fs := fs.push (emit "launch_unrecorded" a)
    if l.gate then
      if !c.completed.le l.instant then fs := fs.push (emit "launched_before_clearance" a)
      if l.treeSha != c.treeSha then fs := fs.push (emit "inputs_differ" a)
      if !(reports.any (·.reader == l.reader)) then fs := fs.push (emit "launch_unrecorded" a)
  for r in reports do
    let a := if r.reader == "A-59" then hashAnchor r.reader else identityAnchor r.reader
    let launches := ls.filter (·.reader == r.reader)
    if launches.size != 1 then fs := fs.push (emit "launch_unrecorded" a)
    else
      let l := launches[0]!
      if !l.gate then fs := fs.push (emit "trial_counted" a)
      if l.treeSha != r.treeSha then fs := fs.push (emit "report_tree_mismatch" a)
  let findings ← match ← evidenceText inp "reads/pre-c6/FINDINGS.tsv" with
    | .error f => return CoreOut.ofFindings (fs.push f)
    | .ok txt => match table "evidence/reads/pre-c6/FINDINGS.tsv" txt #["id", "read", "reader", "finding_sha256", "disposition", "evidence"] true with
      | .error f => return CoreOut.ofFindings (fs.push f)
      | .ok rs => pure rs
  let history ← match ← evidenceText inp "reads/pre-c6/HEAD-LOG.tsv" with
    | .error f => return CoreOut.ofFindings (fs.push f)
    | .ok txt => match table "evidence/reads/pre-c6/HEAD-LOG.tsv" txt #["commit", "committed_at"] with
      | .error f => return CoreOut.ofFindings (fs.push f)
      | .ok rs => pure rs
  let mut hist : Array (String × Instant) := #[]
  for h in history do
    if h[0]!.length < 7 || h[0]!.length > 64 || !h[0]!.toList.all isHexLower then
      return CoreOut.ofFindings (fs.push (inputMalformed "evidence/reads/pre-c6/HEAD-LOG.tsv" "invalid commit identity"))
    let some t := parseRfc3339 h[1]! | return CoreOut.ofFindings (fs.push (inputMalformed "evidence/reads/pre-c6/HEAD-LOG.tsv" "invalid commit time"))
    if hist.any (·.1 == h[0]!) then return CoreOut.ofFindings (fs.push (inputMalformed "evidence/reads/pre-c6/HEAD-LOG.tsv" "duplicate commit"))
    hist := hist.push (h[0]!, t)
  let mut ids : Array String := #[]
  for f in findings do
    let id := f[0]!
    let a := if id == "A-59" then hashAnchor id else identityAnchor id
    if id.isEmpty || ids.contains id || f[1]!.isEmpty || f[2]!.isEmpty || !isHexLower64 f[3]! then
      fs := fs.push (inputMalformed "evidence/reads/pre-c6/FINDINGS.tsv" "invalid finding identity/digest")
    ids := ids.push id
    if f[4]! == "fixed" then
      match hist.find? (·.1 == f[5]!) with
      | none => fs := fs.push (emit "fix_not_in_head" a)
      | some (_, t) => if gates.any (fun l => !t.le l.instant) then fs := fs.push (emit "fix_after_launch" a)
    else if f[4]! == "accepted" || f[4]! == "not-a-fault" then
      let ruling := f[5]!
      if !ruling.startsWith "R" || ruling.length < 2 || !(ruling.toList.drop 1).all Char.isDigit then
        fs := fs.push (emit "disposition_unevidenced" a)
    else fs := fs.push (emit "pre_c6_open" a)
  return CoreOut.ofFindings fs

def control : Control := {
  id := "A-59", family := "read", scope := "book"
  control := "Whole-book reads follow complete unit clearance on the same anonymous read copy"
  redWhen := "a gate launch precedes clearance or a pre-C6 finding is open or late"
  upstream := "candidate read copy, clearance, launch and pre-C6 records", release := "v1"
  edges := #[{
    id := "book_read_order", fromPats := #["book:I", "evidence", "policy", "readfolder:I"],
    toPat := "wholebook:I", check := "book_read_order", status := .built, order := 530 }]
  routes := #[{
    check := "book_read_order", clean := "testdata/chain/A-59/clean", plant := "testdata/chain/A-59/plant-early",
    target := "wholebook:I", key := "launched_before_clearance:opus" }]
  plants := (#[
    ("inputs", "inputs_differ:opus"), ("prec6", "pre_c6_open:F1"), ("clearance-stale", "stale:clearance"),
    ("policy-changed", "read_copy_policy_changed:clearance"), ("report-tree", "report_tree_mismatch:opus"),
    ("trial", "trial_counted:opus"), ("fix-late", "fix_after_launch:F1"), ("fix-missing", "fix_not_in_head:F1"),
    ("ungranted", "disposition_unevidenced:F1"), ("launch-duplicate", "launch_unrecorded:neon"),
    ("no-gate", "none:launch"), ("missing-policy", "input_missing:policy/READ-COPY.toml"),
    ("missing-clearance", "input_missing:evidence/reads/units/CLEARANCE.toml"),
    ("malformed-time", "input_malformed:evidence/reads/book/LAUNCH.tsv"),
    ("empty-launch", "input_empty:evidence/reads/book/LAUNCH.tsv"),
    ("unreadable", "input_unreadable:evidence/reads/units/CLEARANCE.toml"),
    ("reordered", "launched_before_clearance:opus"),
    ("decimal-anchor", "launched_before_clearance:h548108961358"), ("no-evidence", "input_missing:--evidence")
    , ("pin-missing", "input_malformed:evidence/reads/units/CLEARANCE.toml"),
    ("launch-pin-missing", "input_malformed:evidence/reads/book/LAUNCH.tsv"),
    ("job-malformed", "input_malformed:evidence/reads/book/LAUNCH.tsv"),
    ("commit-malformed", "input_malformed:evidence/reads/pre-c6/HEAD-LOG.tsv"),
    ("packet-path", "input_malformed:evidence/reads/book")
  ].map fun (name, key) => {
      check := "book_read_order", fixture := "testdata/chain/A-59/plant-" ++ name,
      target := "wholebook:I", key })
  inputs := #["--evidence:reads/", "--policy:READ-COPY.toml", "candidate cut files (treeSha256 inventory)"]
  causes := #["none", "incomplete", "stale", "read_copy_policy_changed", "launched_before_clearance", "inputs_differ",
    "report_tree_mismatch", "launch_unrecorded", "trial_counted", "pre_c6_open", "fix_not_in_head", "fix_after_launch", "disposition_unevidenced"]
  cores := #[("book_read_order", .global core)]
}
end V1.Controls.A59

/-! ## Adapter -/
-- The frozen fileCoreAdapter binds control.cores.
