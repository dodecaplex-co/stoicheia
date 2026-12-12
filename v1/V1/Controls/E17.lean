import V1.Common
import V1.Controls.Core
import V1.Controls.Adapt

/-!
# E17: every file owned by exactly one unit

Tier `file`: reads `inp.unitErrs` (computed by `checkUnitsOwnership`). Moved verbatim from FIX6C
`V1/Chain/Checks.lean` (`checkAgreeUnits`).

s5-smallest-e (S5 b01 review, astra): the declared files are read first and fail closed (`readTreeInput`), a walked
directory reached through a symlink is `input_unreadable` (`scannedDirErr?`); a file under a walked directory that the
producer skips (another extension, under `.lake`) is held to the same rule (`unowned:<path>`, `multi_owned:<path>`);
a multiple-owner diagnostic is keyed `multi_owned:<path>`, without its count. The unowned diagnostic keeps its FIX5
key, `unit:units/units.json: <path> is owned by 0 units` (its 0 never moves; the route and `Tests.lean` hold it). Not
decided here: an undeclared unowned file deleted (no inventory of the files that must stay is among the inputs).

s5-w2-e (S5 wave 2, the r44 reads): a `.DS_Store` under a walked directory is held to the rule too; a
`units/units.json` that does not parse as the ownership graph is `input_malformed:units/units.json`; a diagnostic that
would leave an empty key segment or one equal to `E17` is hashed (`unitKeySafe`). The loader's own read of
`units/units.json` (`CoreIn.load`, before the core) is the shared layer's, not this file's.
-/

namespace V1.Controls.E17

open V1.Chain
open V1.Controls

/-! ## Core -/

/-- S5 fix loop (s5-smallest-e; the same reader in E01, E03, E06, E09, E12, E16, E17 and X05, the shared layer being
    outside the step): a declared tree input, read fail closed. Absent → `input_missing:<rel>`; a symlink at any
    component below the tree root, a non-directory on the way, or a last entry that is not a regular file (a FIFO, a
    device) → `input_unreadable:<rel>`, never opened; invalid UTF-8 or a short read → `input_unreadable:<rel>`; over
    `limit` bytes, or a carriage return when `noCR` → `input_malformed:<rel>`; empty or blank → `input_empty:<rel>`.
    The root itself may be an alias: the walk starts from its real path (as `readOutside` does). -/
private def readTreeInput (tree : System.FilePath) (rel : String) (noCR : Bool := false)
    (limit : Nat := 16777216) : IO (Except Finding String) := do
  if rel.isEmpty || (System.FilePath.mk rel).isAbsolute || rel.contains '\\' || rel.contains '\x00' ||
      (rel.splitOn "/").any (fun s => s.isEmpty || s == "." || s == "..") then
    return .error (inputUnreadable rel s!"{rel}: not a canonical tree path")
  try
    let mut p ← IO.FS.realPath tree
    let parts := (rel.splitOn "/").toArray
    let mut size := 0
    for i in [:parts.size] do
      p := p / parts[i]!
      let m ← try p.symlinkMetadata catch e =>
        match e with
        | .noFileOrDirectory .. => return .error (inputMissing rel s!"missing {rel}")
        | _ => return .error (inputUnreadable rel s!"{rel}: cannot stat")
      if m.type == .symlink then return .error (inputUnreadable rel s!"{rel}: a symlink on its path")
      if i + 1 < parts.size then
        if m.type != .dir then return .error (inputUnreadable rel s!"{rel}: a non-directory on its path")
      else
        if m.type != .file then return .error (inputUnreadable rel s!"{rel}: not a regular file")
        size := m.byteSize.toNat
    if size > limit then return .error (inputMalformed rel s!"{rel}: over {limit} bytes")
    let bytes ← IO.FS.withFile p .read fun h => h.read (size + 1).toUSize
    if bytes.size != size then return .error (inputUnreadable rel s!"{rel}: short or changed read")
    let some txt := String.fromUTF8? bytes | return .error (inputUnreadable rel s!"{rel}: invalid UTF-8")
    if noCR && txt.contains '\r' then return .error (inputMalformed rel s!"carriage return in {rel}")
    if (trimStr txt).isEmpty then return .error (inputEmpty rel s!"{rel}: empty")
    return .ok txt
  catch e =>
    match e with
    | .noFileOrDirectory .. => return .error (inputMissing rel s!"missing {rel}")
    | _ => return .error (inputUnreadable rel s!"{rel}: unreadable")

/-- s5-smallest-e (the same in E16 and E17): a directory the producer walks, fail closed. Every component below the
    tree root must be a real directory: a symlink (or a file) there is `input_unreadable:<dir>`, since the walk
    (`isPathDir`, which follows links) would have read through it. An absent directory is no finding here: the
    declared files under it say what is missing. -/
private def scannedDirErr? (tree : System.FilePath) (dir : String) : IO (Option Finding) := do
  try
    let mut p ← IO.FS.realPath tree
    for seg in dir.splitOn "/" do
      p := p / seg
      let m ← try p.symlinkMetadata catch _ => return none
      if m.type != .dir then
        return some (inputUnreadable dir s!"{dir}: a symlink or non-directory where a scanned directory is")
    return none
  catch _ => return none

/-- The directories the ownership producer walks (`checkUnitsOwnership`), each with the one extension it keeps. -/
private def scannedDirs : Array (String × String) := #[
  ("book/I", ".md"), ("Elements/BookI", ".lean"), ("heath/I", ".md"), ("mishnah/I", ".md"), ("reading/I", ".md"),
  ("review/I", ".toml"), ("figures/I", ".svg")
]

/-- The files this check is declared to read (`control.inputs`), the unit ones for each unit of the tree. -/
private def declaredFiles (inp : CoreIn) : Array String := Id.run do
  let mut out : Array String := #["units/units.json", "book/I/index.md", "book/I/front.md", "mishnah/intro/I.md"]
  for u in inp.units do
    let nn := pad2 u.num
    out := out ++ #[s!"Elements/BookI/Prop{nn}.lean", s!"heath/I/{nn}.md", s!"book/I/{nn}.md", s!"mishnah/I/{nn}.md",
      s!"reading/I/{nn}.md", s!"review/I/{nn}.toml", s!"figures/I/{nn}.svg"]
  return out

/-- A path as one key anchor: itself when it is a path anchor with no `:`, else its tagged hash. -/
private def pathKeyAnchor (rel : String) : String :=
  if anchorForm? rel == some "path" && !rel.contains ':' then rel else hashAnchor rel

/-- s5-w2-e (S5 wave 2, E17 hole 3): a diagnostic as the `unit:` key's tail: itself (its FIX5 form, as the route's
    `unit:units/units.json: mishnah/intro/I.md is owned by 0 units`), or its tagged hash when it is empty or holds an
    empty colon segment or one equal to the control id `E17` (an unowned `book/I/a::b.md` or `book/I/a:E17:b.md`). -/
private def unitKeySafe (err : String) : String :=
  if err.isEmpty || (err.splitOn ":").any (fun seg => seg.isEmpty || seg == "E17") then hashAnchor err else err

/-- s5-smallest-e (S5 E17 F3): the producer's multiple-owner diagnostic, `units/units.json: <rel> is owned by <n>
    units (...)`, as its path; `none` for any other diagnostic. -/
private def multiOwnedRel? (err : String) : Option String := Id.run do
  let pre := "units/units.json: "
  if !err.startsWith pre then return none
  match (String.ofList (err.toList.drop pre.length)).splitOn " is owned by " with
  | [rel, rest] =>
    if rest.startsWith "0 units" || rel.isEmpty then return none
    let n := rest.toList.takeWhile Char.isDigit
    if n.isEmpty || !(String.ofList (rest.toList.drop n.length)).startsWith " units" then return none
    return some rel
  | _ => return none

/-- s5-smallest-e (S5 E17 F2): the files under the walked directories that the producer does not check (another
    extension, or below a folder it skips such as `.lake`), each held to the same rule: owned by exactly one unit of
    `units/units.json`. A symlink or special entry there is `input_unreadable`. -/
private def uncheckedFileFindings (inp : CoreIn) : IO (Array Finding) := do
  let .ok text ← readTreeUtf8 inp.tree "units/units.json" | return #[]
  let .ok jv := Verify.JValue.parse text | return #[]
  let .ok g := Verify.Graph.parse jv | return #[]
  let mut fs : Array Finding := #[]
  for (dir, ext) in scannedDirs ++ #[("mishnah/intro", "")] do
    if !(← isPathDir (inp.tree / dir)) then continue
    -- s5-w2-e (S5 wave 2, E17 hole 1): `.DS_Store` too (`includeMetadataFiles`): both walkers skipped it.
    let entries? ← try pure (some (← walkTreeEntries (inp.tree / dir) [] [] true)) catch _ => pure none
    let entries ← match entries? with
      | some es => pure es
      | none =>
        fs := fs.push (inputUnreadable dir s!"{dir}: cannot be walked")
        pure #[]
    for (sub, kind) in entries do
      let rel := s!"{dir}/{sub}"
      if kind != .file then
        fs := fs.push (inputUnreadable (pathKeyAnchor rel) s!"{rel}: a symlink or special entry under {dir}")
        continue
      let skipped := (sub.splitOn "/").dropLast.any (defaultSkipDirs.contains ·)
      let producerChecked := if dir == "mishnah/intro" then rel == "mishnah/intro/I.md"
        else sub.endsWith ext && !skipped
      if producerChecked then continue
      let owners := g.units.filter (·.claims rel)
      if owners.size == 0 then
        fs := fs.push { key := s!"unowned:{pathKeyAnchor rel}", msg := s!"units/units.json: {rel} is owned by 0 units" }
      else if owners.size > 1 then
        fs := fs.push {
          key := s!"multi_owned:{pathKeyAnchor rel}"
          msg := s!"units/units.json: {rel} is owned by {owners.size} units ({String.intercalate ", " (owners.map (·.id)).toList})"
        }
  return fs

def core (inp : CoreIn) : IO CoreOut := do
  -- s5-smallest-e (S5 E17 F1, F4): the declared files first, fail closed: a declared file absent, empty or
  -- unreadable is `input_*` (the producer adds a file only when it exists, so its defect vanished with it); a walked
  -- directory reached through a symlink is `input_unreadable`.
  -- s5-w2-e (S5 wave 2, E17 hole 2): `units/units.json` that does not parse as the ownership graph is
  -- `input_malformed:units/units.json` (one with no unit `input_empty`), never a `unit:` diagnostic, and never the
  -- supplemental walk's silent nothing.
  let mut inErrs : Array Finding := #[]
  for rel in declaredFiles inp do
    match ← readTreeInput inp.tree rel with
    | .error e => inErrs := inErrs.push e
    | .ok txt =>
      if rel == "units/units.json" then
        match Verify.JValue.parse txt with
        | .error e => inErrs := inErrs.push (inputMalformed rel s!"{rel}: {e}")
        | .ok jv =>
          match Verify.Graph.parse jv with
          | .error e => inErrs := inErrs.push (inputMalformed rel s!"{rel}: {e}")
          | .ok g => if g.units.isEmpty then inErrs := inErrs.push (inputEmpty rel s!"{rel}: no unit")
  for (dir, _) in scannedDirs ++ #[("mishnah/intro", ".md")] do
    if let some e ← scannedDirErr? inp.tree dir then inErrs := inErrs.push e
  if !inErrs.isEmpty then return CoreOut.ofFindings inErrs
  let mut fs : Array Finding := #[]
  let countKey? := fun (err : String) =>
    if err.startsWith "Book I pages/Lean proposition count mismatch:" then some "count_mismatch:book/I:Elements/BookI"
    else if err.startsWith "expected 48 Book I pages " then some "count_mismatch:book/I"
    else if err.startsWith "expected 48 Book I Lean files " then some "count_mismatch:Elements/BookI"
    else if err.startsWith "units/units.json: expected 48 Book I proposition units " then some "count_mismatch:units/units.json"
    else if err.startsWith "units/units.json: proposition units (" && containsSub err "!= Elements/BookI/Prop*.lean" then
      some "count_mismatch:units/units.json:Elements/BookI"
    else if err.startsWith "units/units.json: proposition units (" && containsSub err "!= book/I/NN.md" then
      some "count_mismatch:units/units.json:book/I"
    else none
  for err in inp.unitErrs do
    -- s5-smallest-e (S5 E17 F3): a multiple-owner key names the path, not the owner count (which moved the key).
    match multiOwnedRel? err with
    | some rel => fs := fs.push { key := s!"multi_owned:{pathKeyAnchor rel}", msg := err }
    | none => fs := fs.push { key := (countKey? err).getD s!"unit:{unitKeySafe err}", msg := err }
  fs := fs ++ (← uncheckedFileFindings inp)
  return CoreOut.ofLegacy fs

def control : Control := {
  id := "E17"
  family := "edition"
  scope := "unit"
  control := "Every file owned by exactly one unit"
  redWhen := "unowned or owned twice"
  upstream := "-"
  release := "all"
  note := "Wrapped v1 agree unit ownership check"
  edges := #[{
    id := "agree_units"
    fromPats := #["page:u", "commentary:u"]
    toPat := "index"
    check := "agree_units"
    status := .built
    order := 240
    note := "Every Book I file across source/page/figure/record directories is owned once in units/units.json"
  }]
  routes := #[{
    check := "agree_units"
    clean := "testdata/chain/clean"
    plant := "testdata/chain/bad-agree-units"
    target := "index"
    key := "unit:units/units.json: mishnah/intro/I.md is owned by 0 units"
    keyPrefix := "unit:"
  }]
  inputs := #[
    "units/units.json", "Elements/BookI/PropNN.lean", "heath/I/NN.md", "book/I/NN.md",
    "mishnah/I/NN.md", "reading/I/NN.md", "review/I/NN.toml", "figures/I/NN.svg",
    "book/I/index.md", "book/I/front.md", "mishnah/intro/I.md"
  ]
  causes := #["unit", "unowned", "multi_owned", "count_mismatch"]
  legacyCauses := #["unit"]
  cores := #[("agree_units", .global core)]
}

end V1.Controls.E17

/-! ## Adapter -/

namespace V1.Chain

def checkAgreeUnits : EdgeCheckFn := V1.Controls.fileCoreAdapter (.global V1.Controls.E17.core)

end V1.Chain
