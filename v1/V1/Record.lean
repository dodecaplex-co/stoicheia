import V1.Common
import V1.Tag
import V1.Reads
import V1.Restamp
import V1.Chain.Types
import V1.Chain.Context
import V1.Controls.E10
import V1.Controls.X07
import V1.Controls.BZ1

/-!
# `v1 record`: write the Book I records' reading fields from the counted unit reads

`v1 record TREE --reads DIR [--work DIR] [--no-git] [--test]`

Writes, in every `review/I/NN.toml` of `TREE`, the reading fields of `[review]` from the reads folder of the
counted unit reads, and nothing else: `read`, `read_lean`, `gate`, `reviewer`, `run`, `unread`, `settled` and the
items of `[review.items]` that the gate tests (the table `itemTable` below). It never writes a stamp
(`fingerprint`, `commit`, `lean`, `text`, `page`, `lemmas`, `verdict`), nor `stage` or `author`: `v1 restamp` writes
the stamps, and since `verdict` binds the reading fields, E10 is red on `verdict` for every record written here
until `v1 restamp` runs next (the command's last line says so).

The reads folder is `v1 reads`' layout, read by `v1 reads`' own functions (`parseUnitsTsv`, `parseReadSetFile`,
`parseSettledTsv`, `checkFamilyGate`; `X07.parseGate` for the gate block's schema): `UNITS.tsv`,
`read-sets/I.N.txt`, `gates/<family>/I.N.json` (the gate blocks), `gates/<family>/I.N.answer.sha256`,
`gates/<family>/I.N.binding.toml` (its `model` and `started_at`) and `settled/OWNER-SETTLED.tsv`; and two more files:
`MANIFEST.tsv`, the manifest of the cut the reads were given (`v1 cut`'s form, `path<TAB>sha256`), and `CUT.tsv`,
`key<TAB>value` lines of which `commit` (the commit the cut was made from, 7 to 40 lower-case hex digits) and
`cut_manifest` (the sha256 of the `MANIFEST.tsv` beside it) are required; any other key is ignored and never copied
into a record. Each unit read set also binds its facts' one-hop lemma files and other Book I proof files reached by the
declaration dependency walk as raw `file:` keys.

The optional Book Zero audit is `bookzero/READ-SET.txt`, `bookzero/PLANTED.tsv` and
`bookzero/gates/{claude,astra}.json`. It is accepted when both complete blocks for `bookzero` have empty supply
and find exactly the planted vetoes at their paths and lines; the verdict does not decide a seeded audit.
The read set binds the plants' true digests. Malformed present audit files refuse the run; absent or unaccepted
audits provide no coverage. Only shared Lean files may use that audit's matching raw digest.

A unit is written only when the read's bytes are the tree's: its proof file `Elements/BookI/PropNN.lean`, every
page input (`E10.pageInputRels`, the list the `page` stamp folds) and every lemma file (`E10.lemmaFileSet` on the
chain context's facts, built as `v1 restamp` builds it) have in `MANIFEST.tsv` the sha256 of the file in `TREE`;
and its read set has the digest `UNITS.tsv` gives it. Otherwise the record is LEFT as it is, and one line says why
(the file, and both digests' first 12 hex digits). A record whose author is neither family, whose reads disagree
(a verdict that is not `UNITS.tsv`'s, a gate block for another unit), whose reviewer's binding names no model, or
that has no `[review.items]` table is LEFT too.

The fields written, by one `key = "value"` line each in place (`V1.Restamp.setKeyLine`, and `setListLine` for
`unread`; a key the record lacks is added at the end of its table):
- `read`: `CUT.tsv`'s `commit`; `read_lean`: `E10.sha16Prefix` of the proof file's bytes in `TREE`;
- `gate`: `claude S V (cut at C); astra S V (cut at C)`, S the gate block's `score`, V its `verdict`, C the commit's
  first 8 hex digits;
- `reviewer`: the reader of the family that did not write the proof (`author` `Claude (Anthropic)`: astra's;
  `OpenAI Codex`: claude's), as `<model>, independent gate reader`, the model as that family's `binding.toml`
  names it;
- `run`: one plain sentence naming the reads by date (`binding.toml`'s `started_at`, else the gate block's
  `completed_at`) and the cut commit, with the two verdicts (`runLine`); with `--test` it begins
  `TEST, not a counted read: `;
- `unread`: `page` unless every page input is a `file:<path>` key of the read set with the file's digest, `lemmas`
  unless every lemma file is covered by the unit read set or, for `sharedLeanFiles`, the accepted Book Zero audit's
  `bookzero/READ-SET.txt`, in that order; `[]` when both are covered;
- the items: `pass` only when both families' gate blocks pass `checkFamilyGate` (CLEAR with `score >= 95`, or NOT
  CLEAR settled in `OWNER-SETTLED.tsv`), carry no `blocks_score: true` supply finding, and every gate test behind
  the item (`itemTable`) was explicitly tested (`tested: true` for vetoes) and did not fire unsettled in either
  block; otherwise `fail`. An item the gate does not test (`signoff`), or one the record holds as `n/a`, is left
  exactly as it is;
- `settled`: the grounds of the settlements `checkFamilyGate` matched, joined by "; ", when a NOT CLEAR was settled;
  when the reads need none, the `settled` line is removed (`removeKeyLine`: the one line, in `setKeyLine`'s form).
`reviewer`, `run`, `gate` and `settled` must be public lines (`publicLineProblem?`: plain, no ruling id
(`V1.Restamp.hasRulingWord`), no path, no file name of the reads folder); a line that fails refuses the run.

It refuses, writes nothing and exits 2: no `--reads`; a reads folder that is not a folder, or lies inside `TREE`;
a work folder inside `TREE`; `TREE/.git` present and `git status` not clean (or `--no-git` given with it); no `.git`
and no `--no-git`; no `CUT.tsv`, a malformed one, or a `cut_manifest` that is not `MANIFEST.tsv`'s sha256; a
malformed `MANIFEST.tsv`, `UNITS.tsv` or `OWNER-SETTLED.tsv`; a malformed gate block of a unit of `TREE`
(`X07.parseGate`), or one with `complete: false`; a manifest that is not of `TREE` (no unit's proof file or page
input has in it the digest it has in `TREE`); a record whose generated public line fails `publicLineProblem?`, or
whose rewrite fails or does not read back; a tree that
changed while the command ran. A chain context that does not build (lake build, fresh facts) writes nothing and
exits 1.

The read-back (Restamp's): before anything is written, every record is planned line by line and read back: each
reading key as planned, and every other line byte for byte as before, the record's text (`text`'s hash), its
stamps, `stage`, `author` and every other key of `[review]` and `[review.items]` unchanged. If any record fails,
nothing is written. After writing, each record written is read again; if one is not as planned, every record is
put back. Output: one line a unit, `RECORD I.N WRITTEN unread=[...] items=...` or `RECORD I.N LEFT <reason>`, then
the summary line; exit 0 when every unit is written, 1 when some are LEFT (the written ones stay), 2 on a refusal.
-/

namespace V1.Record

open V1.Chain

/-! ## What is written -/

/-- The `[review]` keys written here (with the gate-tested items of `[review.items]`). `settled` may be removed. -/
def writtenKeys : Array String := #["read", "read_lean", "gate", "reviewer", "run", "unread", "settled"]

/-- Never written here: the stamps `v1 restamp` writes, and who wrote the proof and at which stage it was read. -/
def neverKeys : Array String := #["commit", "lean", "text", "page", "lemmas", "verdict", "stage", "author"]

/-- The reviewer's role, as the records name it. -/
def reviewerRole : String := "independent gate reader"

/-- One item of `[review.items]` (`review/SCHEMA.md`; `V1.Accept`'s P11 to P16) and the gate tests behind it, from
    the gate rubric (`GATE.md`: vetoes A to E, steps 1 to 4). A test is `veto A` .. `veto E`, or `figures`: step 4's
    comparison of each figure with Heath's, a scoring test (a figure fault is never a veto). No tests: the gate does
    not test the item, and it is left as it is. -/
structure ItemRow where
  item : String
  tests : Array String
  why : String
  deriving Inhabited

/-- The item table. -/
def itemTable : Array ItemRow := #[
  ⟨"statement", #["veto A", "veto E"],
    "A, scope (step 2c: the statement covers the enunciation as Heath reads it); E, an entry not proved"⟩,
  ⟨"passages", #["veto B", "veto D", "veto E"],
    "B, borrowed conclusion (steps 2d and 3); D, proof route (step 3's table against the route label); " ++
    "E, sorry, admit or an axiom outside the foundations in the proof or a helper"⟩,
  ⟨"representations", #["veto A", "veto B", "veto E"],
    "A, a representation or scope tag that leaves out a case (step 2c); B, a hypothesis or definition whose meaning " ++
    "is chosen so that it contains the conclusion (steps 2b and 2d); E, a false claim in the record about the Lean " ++
    "representation (step 4)"⟩,
  ⟨"commentary", #["veto C", "veto E"],
    "C, a false source claim (step 4); E, a false claim about the Lean on the page, in the record, " ++
    "the commentary, the reading note or a docstring (step 4)"⟩,
  ⟨"figures", #["figures"],
    "step 4's comparison of each figure with Heath's (scored, never a veto)"⟩,
  ⟨"signoff", #[], "a reviewer other than the author signs off: not a gate test"⟩]

private def has (s t : String) : Bool := (s.splitOn t).length > 1

private def take12 (s : String) : String := String.ofList (s.toList.take 12)

private def clip (s : String) (n : Nat) : String :=
  if s.length <= n then s else String.ofList (s.toList.take n) ++ "..."

/-- Words of the reads folder's file names, never written into a record. -/
def readsFileWords : Array String := #[".json", ".toml", ".sha256", ".tsv", ".md", ".lean", ".txt", ".binding"]

/-- Why `s` cannot be a public line of a record, or `none`: it must be plain (`V1.Restamp.isPlainLine`), hold no
    ruling id (`V1.Restamp.hasRulingWord`), no path and no file name of the reads folder. -/
def publicLineProblem? (s : String) : Option String :=
  if (trimStr s).isEmpty then some "is empty"
  else if !V1.Restamp.isPlainLine s then some "is not a plain line (a quote, backslash, backtick or control character)"
  else if V1.Restamp.hasRulingWord s then some "holds a ruling id"
  else if s.contains '/' then some "holds a path"
  else if readsFileWords.any (has s ·) then some "holds a file name of the reads folder"
  else none

/-- The reviewer's family: the one that did not write the proof. -/
def reviewerFamily? (author : String) : Option String :=
  if author == "Claude (Anthropic)" then some "astra"
  else if author == "OpenAI Codex" then some "claude"
  else none

private def monthNames : Array String := #["January", "February", "March", "April", "May", "June", "July",
  "August", "September", "October", "November", "December"]

/-- `2026-11-24T09:00:00Z` (or `2026-11-24`) as `24 November 2026`. -/
def longDate? (stamp : String) : Option String := do
  let iso := String.ofList (stamp.toList.take 10)
  if !isIsoDate iso then none
  let y := String.ofList (iso.toList.take 4)
  let m ← (String.ofList ((iso.toList.drop 5).take 2)).toNat?
  let d ← (String.ofList ((iso.toList.drop 8).take 2)).toNat?
  if m < 1 || m > 12 || d < 1 || d > 31 then none
  let name ← monthNames[m - 1]?
  return s!"{d} {name} {y}"

private def distinct (xs : Array String) : Array String :=
  xs.foldl (fun acc x => if acc.contains x then acc else acc.push x) #[]

def renderList (xs : Array String) : String :=
  "[" ++ String.intercalate ", " (xs.toList.map fun x => s!"\"{x}\"") ++ "]"

/-! ## Line rewrites (`V1.Restamp.setKeyLine`'s kin) -/

/-- The lines of `[sec]`: its header's index and the index of the next header (or the end). -/
def sectionBounds (lines : Array String) (sec : String) : Except String (Nat × Nat) := do
  let some start := (List.range lines.size).find? (fun i => V1.Restamp.isTableHeader lines[i]! sec)
    | throw s!"there is no [{sec}] section"
  let mut stop := lines.size
  for i in [start + 1:lines.size] do
    if (V1.Restamp.lstrip lines[i]!).startsWith "[" then
      stop := i
      break
  return (start, stop)

/-- `^\s*key\s*=\s*\[[^\[\]\\]*\]\s*(#.*)?$`: a one-line array. -/
def isPlainListLine (line key : String) : Bool :=
  let l := V1.Restamp.lstrip line
  if !l.startsWith key then false else
  match (V1.Restamp.lstrip (String.ofList (l.toList.drop key.length))).toList with
  | '=' :: r2 =>
    match (V1.Restamp.lstrip (String.ofList r2)).toList with
    | '[' :: r3 =>
      let body := r3.takeWhile (fun c => c != ']' && c != '[' && c != '\\')
      match r3.drop body.length with
      | ']' :: tail =>
        let t := V1.Restamp.lstrip (String.ofList tail)
        t.isEmpty || t.startsWith "#"
      | _ => false
    | _ => false
  | _ => false

/-- `text` with `key = ["a", "b"]` in its `[sec]`, as `setKeyLine` writes a string: the key's line rewritten if it is
    there (a one-line array only), or a new line after the section's last line of content. Nothing else changes. -/
def setListLine (text sec key : String) (values : Array String) : Except String String := do
  for v in values do
    if !V1.Restamp.isPlainLine v then throw s!"a value for {key} is not a plain line"
  let lines := (text.splitOn "\n").toArray
  let (start, stop) ← sectionBounds lines sec
  let newLine := s!"{key} = {renderList values}"
  for i in [start + 1:stop] do
    if V1.Restamp.startsKey lines[i]! key then
      if !isPlainListLine lines[i]! key then
        throw s!"[{sec}] `{key}` is not on a line of its own, as {key} = [...]"
      return String.intercalate "\n" (lines.set! i newLine).toList
  let mut last := start
  for i in [start + 1:stop] do
    let s := V1.Restamp.strip lines[i]!
    if !s.isEmpty && !s.startsWith "#" then last := i
  let out := (lines.extract 0 (last + 1)).push newLine ++ lines.extract (last + 1) lines.size
  return String.intercalate "\n" out.toList

/-- `text` without `[sec]`'s `key = "..."` line, the one line in `setKeyLine`'s form (`isPlainKeyLine`); a key in
    another form refuses. Without the key, `text` is returned as it is. Nothing else changes. -/
def removeKeyLine (text sec key : String) : Except String String := do
  let lines := (text.splitOn "\n").toArray
  let (start, stop) ← sectionBounds lines sec
  for i in [start + 1:stop] do
    if V1.Restamp.startsKey lines[i]! key then
      if !V1.Restamp.isPlainKeyLine lines[i]! key then
        throw s!"[{sec}] `{key}` is not on a line of its own, as {key} = \"...\""
      return String.intercalate "\n" ((lines.extract 0 i) ++ lines.extract (i + 1) lines.size).toList
  return text

/-- Every line of `text` but the lines of the keys written here: `writtenKeys` in `[review]`, `items` in
    `[review.items]`. The read-back compares these, byte for byte, before and after. -/
def otherLines (text : String) (items : Array String) : Array String := Id.run do
  let mut cur := ""
  let mut out : Array String := #[]
  for l in (text.splitOn "\n").toArray do
    if (V1.Restamp.lstrip l).startsWith "[" then
      cur := if V1.Restamp.isTableHeader l "review" then "review"
        else if V1.Restamp.isTableHeader l "review.items" then "review.items" else "other"
    else if cur == "review" && writtenKeys.any (V1.Restamp.startsKey l ·) then continue
    else if cur == "review.items" && items.any (V1.Restamp.startsKey l ·) then continue
    out := out.push l
  return out

/-! ## The reads folder -/

/-- `CUT.tsv`: `key<TAB>value` lines (a first line `key<TAB>value` is a header); `commit` and `cut_manifest`. -/
def parseCutTsv (txt : String) : Except String (String × String) := do
  let mut kv : Std.HashMap String String := {}
  let mut first := true
  for raw in txt.splitOn "\n" do
    if raw.isEmpty then continue
    if raw.contains '\r' then throw "a carriage return (LF line ends only)"
    let cols := raw.splitOn "\t"
    let [k, v] := cols | throw s!"a line that is not key<TAB>value: '{clip raw 60}'"
    if first && k == "key" && v == "value" then
      first := false
      continue
    first := false
    if k.isEmpty then throw "an empty key"
    if kv.contains k then throw s!"the key {k} twice"
    kv := kv.insert k v
  let some commit := kv["commit"]? | throw "no commit"
  if !isHexCommitHash commit then throw s!"commit '{clip commit 60}' is not 7 to 40 lower-case hex digits"
  let some cm := kv["cut_manifest"]? | throw "no cut_manifest"
  if !isHexLower64 cm then throw "cut_manifest is not a sha256 (64 lower-case hex digits)"
  return (commit, cm)

/-- `MANIFEST.tsv` in `v1 cut`'s form: the header `path<TAB>sha256`, then one `path<TAB>sha256` line a file. -/
def parseManifestTsv (txt : String) : Except String (Std.HashMap String String) := do
  match txt.splitOn "\n" with
  | [] => throw "empty"
  | hdr :: rest =>
    if hdr != "path\tsha256" then throw "its first line is not path<TAB>sha256"
    let mut m : Std.HashMap String String := {}
    for raw in rest do
      if raw.isEmpty then continue
      let [p, d] := raw.splitOn "\t" | throw s!"a line that is not path<TAB>sha256: '{clip raw 60}'"
      if !V1.Controls.X07.canonicalRel p || !isHexLower64 d then throw s!"a line that is not path<TAB>sha256: '{clip raw 60}'"
      if m.contains p then throw s!"{p} twice"
      m := m.insert p d
    if m.isEmpty then throw "empty manifest"
    return m

/-- A seeded Book Zero read covers true bytes only when both families find exactly the plants.
    Missing or unaccepted evidence contributes no coverage; malformed present files refuse the run.
    R840.2 (job bzconfirm): `bookzero/CONFIRM.tsv` (BZ1's form) and `bookzero/gates/<fam>.confirm.json` add, for a
    family, at most one warm check of the plants its first block missed (`V1.Controls.BZ1.confirmTally`); then the
    lines say per family what was found cold and what was confirmed warm. No CONFIRM.tsv: no line, as before. -/
def bookZeroAuditLines (dir : System.FilePath) :
    IO (Except String (Std.HashMap String String × Array String)) := do
  let entryExists : System.FilePath → IO Bool := fun p => do
    try let _ ← p.symlinkMetadata; return true catch _ => return false
  if !(← entryExists (dir / "bookzero")) then return .ok ({}, #[])
  if !(← isPathDir (dir / "bookzero")) then return .error "bookzero is not a directory"
  let mut complete := true
  let mut readSet : Std.HashMap String String := {}
  let rsRel := "bookzero/READ-SET.txt"
  if ← entryExists (dir / rsRel) then
    if !(← isRegularFile (dir / rsRel)) then return .error s!"{rsRel}: not a regular file"
    let sha := Base.Sha256.digest (← IO.FS.readBinFile (dir / rsRel))
    let (rs, note) ← parseReadSetFile (dir / rsRel) sha
    if !note.isEmpty then return .error s!"{rsRel}: {note}"
    if rs.isEmpty then return .error s!"{rsRel}: empty read set"
    if rs.toArray.any (fun (k, _) => k.isEmpty || k.toList.any Char.isWhitespace) then
      return .error s!"{rsRel}: malformed read-set key"
    readSet := rs
  else complete := false
  let mut faults : Array V1.Controls.E19.PlantedFault := #[]
  let plantedRel := "bookzero/PLANTED.tsv"
  if ← entryExists (dir / plantedRel) then
    if !(← isRegularFile (dir / plantedRel)) then return .error s!"{plantedRel}: not a regular file"
    let txt ← match ← readUtf8File (dir / plantedRel) with
      | .ok s => pure s
      | .error e => return .error s!"{plantedRel}: {e}"
    match V1.Controls.BZ1.parsePlanted txt none with
      | .ok ps => faults := ps
      | .error f => return .error s!"{plantedRel}: malformed: {f.msg}"
  else complete := false
  if ← entryExists (dir / "bookzero/gates") then
    if !(← isPathDir (dir / "bookzero/gates")) then return .error "bookzero/gates is not a directory"
  let confirmRel := "bookzero/CONFIRM.tsv"
  let hasConfirms ← entryExists (dir / confirmRel)
  let mut confirms : Array V1.Controls.BZ1.ConfirmRow := #[]
  if hasConfirms then
    if !(← isRegularFile (dir / confirmRel)) then return .error s!"{confirmRel}: not a regular file"
    let txt ← match ← readUtf8File (dir / confirmRel) with
      | .ok s => pure s
      | .error e => return .error s!"{confirmRel}: {e}"
    match V1.Controls.BZ1.parseConfirmRows confirmRel txt with
      | .ok rows => confirms := rows
      | .error f => return .error s!"{confirmRel}: malformed: {f.msg}"
  let mut lines : Array String := #[]
  let mut accepted := true
  for fam in #["claude", "astra"] do
    let mut confirm? : Option (Base.Value × Array String) := none
    if let some c := confirms.find? (·.family == fam) then
      let crel := s!"bookzero/gates/{fam}.confirm.json"
      if !(← isRegularFile (dir / crel)) then return .error s!"{crel}: CONFIRM.tsv names a confirm of {fam}, and its block is not a regular file"
      let ctxt ← match ← readUtf8File (dir / crel) with
        | .ok s => pure s
        | .error e => return .error s!"{crel}: {e}"
      let cgate ← match V1.Controls.E19.strictJson ctxt with
        | .ok g => pure g
        | .error e => return .error s!"{crel}: malformed gate block: {e}"
      confirm? := some (cgate, c.places)
    let rel := s!"bookzero/gates/{fam}.json"
    if !(← entryExists (dir / rel)) then
      complete := false
      if confirm?.isSome then
        lines := lines.push s!"RECORD BOOKZERO {fam}: a confirm with no first answer: refused (R840.2)"
      continue
    if !(← isRegularFile (dir / rel)) then return .error s!"{rel}: not a regular file"
    let txt ← match ← readUtf8File (dir / rel) with
      | .ok s => pure s
      | .error e => return .error s!"{rel}: {e}"
    let gate ← match V1.Controls.E19.strictJson txt with
      | .ok g => pure g
      | .error e => return .error s!"{rel}: malformed gate block: {e}"
    let some unit := valFieldStr? gate "unit" | return .error s!"{rel}: missing string unit"
    let some (.bool done) := valField? gate "complete" | return .error s!"{rel}: missing boolean complete"
    let some supply := valField? gate "supply" >>= valList? | return .error s!"{rel}: missing supply array"
    let some items := valField? gate "findings" >>= fun f => valField? f "veto" >>= valList?
      | return .error s!"{rel}: missing findings.veto array"
    if items.any (fun item => (valFieldStr? item "veto").isNone ||
        (valFieldStr? item "at").isNone) then
      return .error s!"{rel}: malformed findings.veto item"
    if let some vetsVal := valField? gate "vetoes" then
      let some vets := valDict? vetsVal | return .error s!"{rel}: malformed vetoes object"
      for (v, detail) in vets do
        match valField? detail "fires" with
        | some (.bool false) => pure ()
        | some (.bool true) =>
          if !items.any (fun item => valFieldStr? item "veto" == some v) then accepted := false
        | _ => return .error s!"{rel}: malformed vetoes.{v}.fires"
        match valField? detail "tested" with
        | none => pure ()
        | some (.bool true) => pure ()
        | some (.bool false) => accepted := false
        | some _ => return .error s!"{rel}: malformed vetoes.{v}.tested"
    let tally := V1.Controls.BZ1.confirmTally faults gate confirm?
    if hasConfirms then lines := lines.push s!"RECORD BOOKZERO {V1.Controls.BZ1.Tally.text fam tally}"
    if unit != "bookzero" || !done || !supply.isEmpty ||
        !items.all (fun item => faults.any (fun fault => V1.Controls.BZ1.findingMatches fault item)) ||
        !faults.all (fun fault => items.any (V1.Controls.BZ1.findingMatches fault) || tally.warm.contains fault.id) ||
        !tally.refused.isEmpty then
      accepted := false
  if !complete || !accepted || faults.isEmpty || !faults.all (fun f => readSet["file:" ++ f.path]? == some f.trueSha) then
    if hasConfirms then lines := lines.push "RECORD BOOKZERO audit not accepted: no coverage"
    return .ok ({}, lines)
  if hasConfirms then lines := lines.push "RECORD BOOKZERO audit accepted (R840.2: the warm checks above)"
  return .ok (readSet, lines)

/-- The audit's coverage alone (the form before R840.2's lines). -/
def bookZeroAudit (dir : System.FilePath) : IO (Except String (Std.HashMap String String)) := do
  return (← bookZeroAuditLines dir).map (·.1)

/-- The reads folder, as read before any record is planned. -/
structure Reads where
  dir : System.FilePath
  commit : String
  manifest : Std.HashMap String String
  units : Std.HashMap String UnitTsvRow
  settled : Array Settlement
  /-- Gate blocks by `family/unit`, each parsed by `X07.parseGate` and complete. -/
  gates : Std.HashMap String V1.Controls.X07.Gate
  bookZero : Std.HashMap String String := {}
  sharedLean : Array String := #[]

/-- `binding.toml`'s `model` and `started_at`. -/
def readBinding (dir : System.FilePath) (fam u : String) : IO (Except String (String × String)) := do
  let p := dir / s!"gates/{fam}/{u}.binding.toml"
  if !(← isRegularFile p) then return .error s!"{fam}: no binding gates/{fam}/{u}.binding.toml"
  let txt ← match ← readUtf8File p with
    | .ok s => pure s
    | .error _ => return .error s!"{fam}: gates/{fam}/{u}.binding.toml cannot be read"
  let doc ← match parseTomlStr txt with
    | .ok d => pure d
    | .error e => return .error s!"{fam}: gates/{fam}/{u}.binding.toml: {e}"
  return .ok (trimStr ((valFieldStr? doc "model").getD ""), trimStr ((valFieldStr? doc "started_at").getD ""))

/-- One family's read of one unit. -/
structure FamilyRead where
  fam : String
  gate : V1.Controls.X07.Gate
  /-- `checkFamilyGate`'s verdict: CLEAR, or NOT CLEAR settled. -/
  ok : Bool
  probs : Array String
  grounds : Array String
  model : String
  date : String

/-- The tests a block's supply findings block: `blocks: <veto>`, and `blocks_score: true` (the figure comparison). -/
def blockedTests (g : V1.Controls.X07.Gate) : Array String := Id.run do
  let mut out : Array String := #[]
  for s in (valField? g.doc "supply" >>= valList?).getD #[] do
    if let some b := valFieldStr? s "blocks" then out := out.push s!"veto {b}"
    if valField? s "blocks_score" == some (.bool true) then out := out.push "figures"
  return out

/-- Whether veto `letter` has explicit `tested: true` in `g.doc`. -/
def vetoTestedTrue (g : V1.Controls.X07.Gate) (letter : String) : Bool :=
  (valField? g.doc "vetoes" >>= fun vs => valField? vs letter >>= fun v => valField? v "tested") == some (.bool true)

/-- A gate test passes in one family's block when it was explicitly tested (`tested: true` for vetoes, not blocked
    by a supply finding) and did not fire unsettled (`checkFamilyGate`'s `unsettled veto` problem). -/
def testPasses (f : FamilyRead) (test : String) : Bool :=
  let untested := f.gate.untested.map (fun l => s!"veto {l}") ++ blockedTests f.gate
  let explicitOk := if test.startsWith "veto " then vetoTestedTrue f.gate (String.ofList (test.toList.drop 5)) else true
  explicitOk && !untested.contains test && !f.probs.any (fun p => has p s!"{f.fam}: unsettled {test}")

/-- The item's value from both families' reads (`itemTable`). -/
def itemValue (row : ItemRow) (fams : Array FamilyRead) : String :=
  if fams.all (·.ok) && row.tests.all (fun t => fams.all (testPasses · t)) then "pass" else "fail"

/-- The run line (one sentence; no path, ruling id or person). -/
def runLine (test : Bool) (dates : Array String) (commit8 : String) (fams : Array FamilyRead) : String :=
  let pieces := fams.map fun f =>
    s!"{f.fam} {f.gate.score} {f.gate.verdict}" ++ (if f.grounds.isEmpty then "" else ", settled by the edition's owner")
  let pre := if test then "TEST, not a counted read: " else ""
  pre ++ s!"Read whole by both families in the unit reads of {String.intercalate " and " dates.toList}, " ++
    s!"at the cut of commit {commit8}, whose proof file, page inputs and lemma files are byte for byte the tree's, " ++
    s!"with the verdicts {String.intercalate "; " pieces.toList}."

/-! ## One record -/

structure Plan where
  unit : BookIUnit
  rel : String
  oldText : String
  newText : String
  unread : Array String
  /-- `[review.items]` as it reads after the rewrite, in the record's order. -/
  items : Array (String × String)
  deriving Inhabited

inductive UnitPlan where
  | written (p : Plan)
  | left (why : String)
  deriving Inhabited

/-- Plan `u`'s record from the reads: `.error` is a rewrite that fails or does not read back (the whole run
    refuses); `.left` a unit whose reads are not of the tree's bytes, or cannot say what to write. Writes nothing. -/
def planUnit (ctx : ChainCtx) (r : Reads) (u : BookIUnit) (test : Bool) : IO (Except String UnitPlan) := do
  let tree := ctx.tree
  let nn := pad2 u.num
  let rel := s!"review/I/{nn}.toml"
  let leanRel := s!"Elements/BookI/Prop{nn}.lean"
  let left : String → IO (Except String UnitPlan) := fun why => pure (.ok (.left why))
  if !(← isRegularFile (tree / rel)) then return ← left s!"{rel} is missing"
  let old ← match ← readUtf8File (tree / rel) with
    | .ok s => pure s
    | .error _ => return ← left s!"{rel} cannot be read as UTF-8"
  if old.contains '\r' then return ← left s!"{rel}: a carriage return in the record (LF line ends only)"
  let oldDoc ← match parseTomlStr old with
    | .ok d => pure d
    | .error e => return ← left s!"{rel}: {e}"
  let some oldRev := valField? oldDoc "review" | return ← left s!"{rel} has no [review]"
  let some oldItemsV := valField? oldRev "items" | return ← left s!"{rel} has no [review.items] table to write the items in"
  let oldItems := (valDict? oldItemsV).getD #[]
  let author := (valFieldStr? oldRev "author").getD ""
  let some revFam := reviewerFamily? author
    | return ← left s!"{rel}: the author '{clip author 40}' is neither Claude (Anthropic) nor OpenAI Codex, so no family is the reviewer's"
  -- The unit's reads.
  let some row := r.units[u.short]? | return ← left s!"UNITS.tsv has no row for {u.short}"
  let (rs, note) ← parseReadSetFile (r.dir / s!"read-sets/{u.short}.txt") row.digest
  if !note.isEmpty then return ← left s!"read-sets/{u.short}.txt: {note}"
  -- The bytes read are the tree's: the proof file, every page input, every lemma file.
  let pages ← V1.Controls.E10.pageInputRels tree u
  let lemmas ← match V1.Controls.E10.lemmaFileSet (V1.Controls.E10.facts ctx u) u with
    | .ok fs => pure fs
    | .error f => return ← left s!"its lemma files are unknown: {f.msg}"
  let mut digests : Std.HashMap String String := {}
  for f in #[leanRel] ++ pages ++ lemmas do
    let p ← match ← verifyPathUnderTree tree f with
      | .ok p => pure p
      | .error e => return ← left s!"{f}: {e}"
    let d := Base.Sha256.digest (← IO.FS.readBinFile p)
    match r.manifest[f]? with
    | none => return ← left s!"{f}: not in the reads' MANIFEST.tsv (the tree {take12 d})"
    | some md =>
      if md != d then return ← left s!"{f}: the reads' MANIFEST.tsv has {take12 md}, the tree {take12 d}"
    digests := digests.insert f d
  -- Both families' reads, judged by `v1 reads`' own checker.
  let mut fams : Array FamilyRead := #[]
  for fam in #["claude", "astra"] do
    let some g := r.gates[s!"{fam}/{u.short}"]? | return ← left s!"{fam}: no gate block gates/{fam}/{u.short}.json"
    let tsvVerdict := if fam == "claude" then row.claude else row.astra
    let (ok, probs, settledDesc) ← checkFamilyGate tree r.dir u.short fam tsvVerdict r.settled
    let bad := probs.filter fun p => !(has p ": unsettled veto " || has p ": unsettled supply " ||
      has p ": NOT CLEAR with no fired veto or blocking supply")
    if !bad.isEmpty then return ← left s!"the reads disagree: {String.intercalate "; " bad.toList}"
    let grounds := settledDesc.filterMap fun d =>
      (r.settled.find? fun s => s.unit == u.short && d.endsWith s!"[{s.ruling}] {s.ground}").map (·.ground)
    if grounds.size != settledDesc.size then
      return ← left s!"{fam}: matched settlement description had no ground in OWNER-SETTLED.tsv"
    let (model, started) ← match ← readBinding r.dir fam u.short with
      | .ok mb => pure mb
      | .error e => if fam == revFam then return ← left e else pure ("", "")
    let some date := (longDate? started) <|> (longDate? ((valFieldStr? g.doc "completed_at").getD ""))
      | return ← left s!"{fam}: no date for the read (binding started_at, or the gate block's completed_at)"
    let supply := (valField? g.doc "supply" >>= valList?).getD #[]
    let blockedScore := supply.any fun s => valField? s "blocks_score" == some (.bool true)
    let ok' := ok && !blockedScore && (g.verdict != "CLEAR" || g.score >= 95)
    fams := fams.push { fam, gate := g, ok := ok', probs, grounds, model, date }
  let some rev := fams.find? (·.fam == revFam) | return ← left s!"no read of {revFam}"
  if rev.model.isEmpty || rev.model.contains ',' then
    return ← left s!"{revFam}: gates/{revFam}/{u.short}.binding.toml names no model (one name, no comma)"
  -- The fields.
  let commit8 := String.ofList (r.commit.toList.take 8)
  let gateLine := String.intercalate "; "
    (fams.map fun f => s!"{f.fam} {f.gate.score} {f.gate.verdict} (cut at {commit8})").toList
  let reviewer := s!"{rev.model}, {reviewerRole}"
  let run := runLine test (distinct (fams.map (·.date))) commit8 fams
  let grounds := distinct (fams.foldl (fun acc f => acc ++ f.grounds) #[])
  let settled? := if grounds.isEmpty then none else some (String.intercalate "; " grounds.toList)
  let publicLines := #[("gate", gateLine), ("reviewer", reviewer), ("run", run)] ++
    (match settled? with | some s => #[("settled", s)] | none => #[])
  for (k, v) in publicLines do
    if let some why := publicLineProblem? v then return .error s!"{rel}: the {k} line {why}"
  let readLean := V1.Controls.E10.sha16Prefix (← IO.FS.readBinFile (tree / leanRel))
  let covered := fun (fs : Array String) => fs.all fun f => rs[s!"file:{f}"]? == digests[f]?
  let bookZeroCovered := fun f => r.sharedLean.contains f && r.bookZero[s!"file:{f}"]? == digests[f]?
  let lemmasCovered := lemmas.all fun f => covered #[f] || bookZeroCovered f
  let unread := (if covered pages then #[] else #["page"]) ++ (if lemmasCovered then #[] else #["lemmas"])
  let mut itemWrites : Array (String × String) := #[]
  for row in itemTable do
    if row.tests.isEmpty then continue
    let cur := match oldItems.find? (fun p => p.1 == row.item) with
      | some (_, v) => valStr? v
      | none => none
    if cur == some "n/a" then continue
    itemWrites := itemWrites.push (row.item, itemValue row fams)
  -- The rewrite, line by line.
  let strWrites : Array (String × String) := #[("read", r.commit), ("read_lean", readLean), ("gate", gateLine),
    ("reviewer", reviewer), ("run", run)]
  let mut t := old
  for (k, v) in strWrites do
    match V1.Restamp.setKeyLine t "review" k v with
    | .ok t' => t := t'
    | .error e => return .error s!"{rel}: {e}"
  match setListLine t "review" "unread" unread with
  | .ok t' => t := t'
  | .error e => return .error s!"{rel}: {e}"
  let settledRes := match settled? with
    | some s => V1.Restamp.setKeyLine t "review" "settled" s
    | none => removeKeyLine t "review" "settled"
  match settledRes with
  | .ok t' => t := t'
  | .error e => return .error s!"{rel}: {e}"
  for (k, v) in itemWrites do
    match V1.Restamp.setKeyLine t "review.items" k v with
    | .ok t' => t := t'
    | .error e => return .error s!"{rel}: {e}"
  -- Read back: each reading key as planned; every other line, the text, the stamps and the other keys as before.
  let newDoc ← match parseTomlStr t with
    | .ok d => pure d
    | .error e => return .error s!"{rel}: does not parse after rewrite: {e}"
  let some newRev := valField? newDoc "review" | return .error s!"{rel}: [review] lost in rewrite"
  for (k, v) in strWrites do
    let got := (valFieldStr? newRev k).getD ""
    if got != v then return .error s!"{rel}: review.{k} reads back as '{clip got 60}', not '{clip v 60}'"
  let gotUnread := valField? newRev "unread" >>= valList?
  if gotUnread.map (·.size) != some unread.size || gotUnread.map (·.filterMap valStr?) != some unread then
    return .error s!"{rel}: review.unread does not read back as {renderList unread}"
  if (valFieldStr? newRev "settled") != settled? || (settled?.isNone && (valField? newRev "settled").isSome) then
    return .error s!"{rel}: review.settled does not read back as planned"
  let newItemsV := (valField? newRev "items").getD .null
  for (k, v) in itemWrites do
    if valFieldStr? newItemsV k != some v then return .error s!"{rel}: review.items.{k} does not read back as '{v}'"
  if otherLines old (itemWrites.map (·.1)) != otherLines t (itemWrites.map (·.1)) then
    return .error s!"{rel}: a line other than the reading keys changed in rewrite"
  match computeExpectedTextHash oldDoc, computeExpectedTextHash newDoc with
  | .ok a, .ok b => if a != b then return .error s!"{rel}: the record's text changed in rewrite"
  | _, _ => return .error s!"{rel}: the record's text cannot be hashed"
  if (valField? oldDoc "statement" >>= fun s => valFieldStr? s "fingerprint") !=
      (valField? newDoc "statement" >>= fun s => valFieldStr? s "fingerprint") then
    return .error s!"{rel}: statement.fingerprint changed in rewrite"
  if !V1.Restamp.sameJson (V1.Restamp.dropKeys oldRev (writtenKeys.push "items"))
      (V1.Restamp.dropKeys newRev (writtenKeys.push "items")) then
    return .error s!"{rel}: a stamp, stage, author or other key of [review] changed in rewrite"
  if !V1.Restamp.sameJson (V1.Restamp.dropKeys oldItemsV (itemWrites.map (·.1)))
      (V1.Restamp.dropKeys newItemsV (itemWrites.map (·.1))) then
    return .error s!"{rel}: an item not written here changed in rewrite"
  let items := ((valDict? newItemsV).getD #[]).map fun (k, v) => (k, (valStr? v).getD "?")
  return .ok (.written { unit := u, rel, oldText := old, newText := t, unread, items })

/-! ## The command -/

structure Opts where
  tree : System.FilePath
  reads? : Option System.FilePath := none
  work? : Option System.FilePath := none
  noGit : Bool := false
  test : Bool := false

structure Result where
  outcome : Outcome
  /-- `RECORD` lines: the refusal's context, or one line a unit. -/
  lines : Array String
  detail : String
  /-- The records whose bytes changed. -/
  changed : Nat := 0

/-- The last line printed when a record changed: `verdict` binds the reading fields. -/
def e10Note (n : Nat) : String :=
  s!"RECORD next: `verdict` binds the reading fields, so E10 is red on `verdict` for the {n} record(s) written " ++
    "until `v1 restamp` runs next"

private def restore (tree : System.FilePath) (written : Array Plan) : IO (Array String) := do
  let mut errs : Array String := #[]
  for p in written do
    try IO.FS.writeFile (tree / p.rel) p.oldText
    catch e => errs := errs.push s!"RECORD could not restore {p.rel}: {e}"
  return errs

private def readText (p : System.FilePath) (what : String) : IO (Except String String) := do
  if !(← isRegularFile p) then return .error s!"no {what}"
  match ← readUtf8File p with
  | .ok s => return .ok s
  | .error _ => return .error s!"{what} cannot be read as UTF-8"

def recordImpl (requireAll48 : Bool) (o : Opts) : IO Result := do
  let tree := o.tree
  let refuse : Array String → String → IO Result := fun log why =>
    pure { outcome := .badInput, lines := log, detail := s!"refused, nothing written: {why}" }
  if !(← isPathDir tree) then return ← refuse #[] s!"not a directory: {tree}"
  let treeSha ← match ← treeSha256 tree with
    | .ok s => pure s
    | .error e => return ← refuse #[] e
  let mut log : Array String := #[s!"RECORD tree_sha256 {treeSha}"]
  -- The reads folder and the work folder: given, and outside the tree.
  let some readsDir := o.reads?
    | return ← refuse log "no reads folder (--reads DIR: the counted unit reads, with CUT.tsv and MANIFEST.tsv)"
  if !(← isPathDir readsDir) then return ← refuse log s!"the reads folder {readsDir} is not a directory"
  if ← pathsOverlapOrSame tree readsDir then return ← refuse log s!"the reads folder {readsDir} lies inside the tree"
  let work ← match o.work? with
    | some w => pure w
    | none => defaultWorkDir tree
  if ← pathsOverlapOrSame tree work then return ← refuse log s!"the work folder {work} lies inside the tree"
  -- The checkout: clean, or a copy said to be one.
  if ← (tree / ".git").pathExists then
    if o.noGit then return ← refuse log "--no-git given, but the tree has .git; its status is checked"
    match ← V1.Restamp.checkGitCommit tree "HEAD" with
    | .ok full => log := log.push s!"RECORD HEAD {full}; working tree clean"
    | .error e => return ← refuse log s!"the checkout is not clean at HEAD: {e}"
  else if !o.noGit then
    return ← refuse log "the tree has no .git, so its status cannot be checked; run it in a clean checkout, or pass --no-git for a copy"
  -- CUT.tsv and the manifest it binds.
  let cutTxt ← match ← readText (readsDir / "CUT.tsv") "CUT.tsv in the reads folder" with
    | .ok s => pure s
    | .error e => return ← refuse log e
  let (commit, cutManifest) ← match parseCutTsv cutTxt with
    | .ok p => pure p
    | .error e => return ← refuse log s!"CUT.tsv: {e}"
  let mPath := readsDir / "MANIFEST.tsv"
  if !(← isRegularFile mPath) then return ← refuse log "no MANIFEST.tsv in the reads folder"
  let mBytes ← IO.FS.readBinFile mPath
  let mSha := Base.Sha256.digest mBytes
  if mSha != cutManifest then
    return ← refuse log s!"CUT.tsv's cut_manifest {take12 cutManifest} is not MANIFEST.tsv's sha256 {take12 mSha}"
  let some mTxt := String.fromUTF8? mBytes | return ← refuse log "MANIFEST.tsv is not UTF-8"
  let manifest ← match parseManifestTsv mTxt with
    | .ok m => pure m
    | .error e => return ← refuse log s!"MANIFEST.tsv: {e}"
  log := log.push s!"RECORD reads of the cut at {commit}; MANIFEST.tsv {take12 mSha}, {manifest.size} files"
  -- `v1 reads`' tables.
  let unitRows ← match ← parseUnitsTsv (readsDir / "UNITS.tsv") with
    | .ok m => pure m
    | .error e => return ← refuse log s!"UNITS.tsv: {e}"
  let settled ← match ← parseSettledTsv (readsDir / "settled/OWNER-SETTLED.tsv") with
    | .ok xs => pure xs
    | .error e => return ← refuse log s!"OWNER-SETTLED.tsv: {e}"
  let units ← match ← loadBookIUnits tree requireAll48 with
    | .ok us => pure us
    | .error e => return ← refuse log e
  -- Every gate block of the tree's units: X07's schema, and a complete read.
  let mut gates : Std.HashMap String V1.Controls.X07.Gate := {}
  for u in units do
    for fam in #["claude", "astra"] do
      let rel := s!"gates/{fam}/{u.short}.json"
      if !(← isRegularFile (readsDir / rel)) then continue
      let txt ← match ← readUtf8File (readsDir / rel) with
        | .ok s => pure s
        | .error _ => return ← refuse log s!"the gate block {rel} is not UTF-8"
      let g ← match V1.Controls.X07.parseGate rel txt with
        | .ok g => pure g
        | .error f => return ← refuse log s!"the gate block {rel} is malformed: {f.msg}"
      if !g.complete then return ← refuse log s!"the gate block {rel} says complete: false: the read was not done"
      gates := gates.insert s!"{fam}/{u.short}" g
  -- A manifest of another tree: no unit's proof file or page input has there the digest it has here.
  let mut anyMatch := false
  for u in units do
    for f in #[s!"Elements/BookI/Prop{pad2 u.num}.lean"] ++ (← V1.Controls.E10.pageInputRels tree u) do
      if ← isRegularFile (tree / f) then
        if manifest[f]? == some (Base.Sha256.digest (← IO.FS.readBinFile (tree / f))) then anyMatch := true
  if !anyMatch then
    return ← refuse log "the reads' MANIFEST.tsv is not of this tree: no unit's proof file or page input has there the digest it has in the tree"
  let bookZero ← match ← bookZeroAuditLines readsDir with
    | .ok (m, ls) => log := log ++ ls; pure m
    | .error e => return ← refuse log e
  let sharedLean ← if bookZero.isEmpty then pure #[] else sharedLeanFiles tree units
  let reads : Reads := { dir := readsDir, commit, manifest, units := unitRows, settled, gates, bookZero, sharedLean }
  -- The chain context, as `v1 restamp` builds it: the lemma files are E10's.
  let ctx ← match ← buildChainCtx tree work none requireAll48 with
    | .ok c => pure c
    | .error e => return { outcome := .fail, lines := log, detail := s!"nothing written: chain context: {e}" }
  if !ctx.buildOk then
    return { outcome := .fail, lines := log, detail := "nothing written: lake build failed in the chain context, so the lemma files are unknown" }
  if !ctx.factsOutcome.isPass || ctx.freshByRef.isEmpty then
    return { outcome := .fail, lines := log, detail := "nothing written: no fresh facts from Certificate/Facts.lean, so the lemma files are unknown" }
  if requireAll48 && ctx.units.size != 48 then
    return { outcome := .fail, lines := log, detail := s!"nothing written: {ctx.units.size} units, not 48" }
  -- Plan every record; a rewrite that fails or does not read back refuses the whole run.
  let mut plans : Array (BookIUnit × UnitPlan) := #[]
  let mut errs : Array String := #[]
  for u in ctx.units do
    match ← planUnit ctx reads u o.test with
    | .ok p => plans := plans.push (u, p)
    | .error e => errs := errs.push e
  if !errs.isEmpty then
    for e in errs do log := log.push s!"RECORD cannot rewrite {e}"
    return ← refuse log s!"{errs.size} record(s) refused: {clip (String.intercalate "; " errs.toList) 120}"
  match ← treeSha256 tree with
  | .ok s => if s != treeSha then return ← refuse log "the tree changed while the reads were checked"
  | .error e => return ← refuse log e
  -- Write, then read every record written again; on any failure put every one back.
  let toWrite := plans.filterMap fun (_, p) => match p with
    | .written pl => if pl.newText == pl.oldText then none else some pl
    | .left _ => none
  let mut written : Array Plan := #[]
  let mut writeErr? : Option String := none
  for p in toWrite do
    try
      let tmp := tree / (p.rel ++ ".record-tmp")
      IO.FS.writeFile tmp p.newText
      IO.FS.rename tmp (tree / p.rel)
      written := written.push p
    catch e =>
      writeErr? := some s!"{p.rel}: {e}"
      break
  if writeErr?.isNone then
    for p in written do
      let back ← try IO.FS.readFile (tree / p.rel) catch _ => pure ""
      if back != p.newText then
        writeErr? := some s!"{p.rel} does not read back as written"
        break
  if let some e := writeErr? then
    let rErrs ← restore tree written
    return { outcome := .fail, lines := log ++ rErrs, detail := s!"write failed ({e}); every record put back as it was" }
  let mut nWritten := 0
  let mut nLeft := 0
  for (u, p) in plans do
    match p with
    | .written pl =>
      nWritten := nWritten + 1
      let items := String.intercalate "," (pl.items.toList.map fun (k, v) => s!"{k}:{v}")
      log := log.push s!"RECORD {u.short} WRITTEN unread={renderList pl.unread} items={items}"
    | .left why =>
      nLeft := nLeft + 1
      log := log.push s!"RECORD {u.short} LEFT {why}"
  let after ← match ← treeSha256 tree with
    | .ok s => pure (take12 s)
    | .error e => pure s!"? ({e})"
  let detail := s!"{nWritten} of {plans.size} records written, {nLeft} left, {written.size} changed; " ++
    s!"the reads of the cut at {String.ofList (commit.toList.take 8)}{if o.test then " (TEST)" else ""}; tree_sha256 after {after}"
  return { outcome := if nLeft == 0 then .pass else .fail, lines := log, detail, changed := written.size }

def recordTree (o : Opts) : IO Result := recordImpl true o

/-- Test-only: single-proposition fixtures (units not required to be 48), as `restampTreeFixture`. -/
def recordTreeFixture (o : Opts) : IO Result := recordImpl false o

def usageText : String :=
  "usage: v1 record TREE --reads DIR [--work DIR] [--no-git] [--test]"

def runRecord (args : List String) : IO UInt32 := do
  let mut o : Opts := { tree := "" }
  let mut haveTree := false
  let mut rest := args
  while !rest.isEmpty do
    match rest with
    | "--reads" :: d :: xs => o := { o with reads? := some d }; rest := xs
    | "--work" :: d :: xs => o := { o with work? := some d }; rest := xs
    | "--no-git" :: xs => o := { o with noGit := true }; rest := xs
    | "--test" :: xs => o := { o with test := true }; rest := xs
    | a :: xs =>
      if a.startsWith "-" || haveTree then
        return ← printSummary "record" .badInput s!"unexpected argument: {a}; {usageText}"
      o := { o with tree := a }
      haveTree := true
      rest := xs
    | [] => break
  if !haveTree then return ← printSummary "record" .badInput usageText
  let r ← recordTree o
  for l in r.lines do IO.println l
  let code ← printSummary "record" r.outcome r.detail
  if r.changed > 0 then IO.println (e10Note r.changed)
  return code

end V1.Record
