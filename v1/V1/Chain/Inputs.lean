import V1.Common
import V1.Reads
import V1.Agree
import Verify.Model

/-!
# File-level inputs of the chain (E1; GF-01, `release/e1v2/INTERFACE.md` parts 8 and 9)

Moved unchanged out of `V1/Chain/Context.lean`, so that a control's core can load its inputs without the Lean step
(`lake build`, the probe, the kernel): the Heath store, the node-file resolver, the overlap catalogue (X05's
producer). Changes, each marked `E1:`:
- `loadHeathTextStore` is public and its tree fallback is off unless asked for (hole 2);
- the node walk skips `.v1-inputs/` (a fixture's inputs from outside the tree);
- new: the one resolver of the inputs from outside the tree (`resolveOutsideInputs`, hole 2), the RFC 3339 reader
  (`parseRfc3339`, hole 4), and the evidence and policy nodes' digests (`inputNodeDigests`, hole 7).
-/

namespace V1.Chain

/-- E1: moved from `Context.lean`, unchanged. -/
structure OverlapRow where
  rowId : String
  rowDigest : String
  line : String
  refs : Array String
  rules : Array String
  kindPrefix : String
  auditCol : String
  deriving Inhabited

/-- E1: moved from `Context.lean`, unchanged. -/
structure OverlapParseError where
  key : String
  msg : String
  deriving Repr, BEq, Inhabited

structure HeathTextStore where
  dir? : Option System.FilePath := none
  vol1Xml : Array String := #[]
  vol2Xml : Array String := #[]
  hasXml1 : Bool := false
  hasXml2 : Bool := false
  deriving Inhabited

private def extractBacktickSpans (s : String) : Array String := Id.run do
  let cs := s.toList.toArray
  let mut out : Array String := #[]
  let mut i := 0
  while i < cs.size do
    if cs[i]! == '`' then
      let jStart := i + 1
      let mut j := jStart
      while j < cs.size && cs[j]! != '`' do j := j + 1
      if j < cs.size && j > jStart then
        out := out.push (String.ofList (cs.extract jStart j).toList)
        i := j + 1
        continue
    i := i + 1
  return out

private def overlapKindFromCol (col3 : String) : String :=
  let low := trimStr col3 |>.toLower
  if low.startsWith "states" then "states"
  else if low.startsWith "gives" then "gives"
  else if low.startsWith "supplies" || low.startsWith "step" then "step"
  else if low.startsWith "equivalent" then "equivalent"
  else (low.splitOn ":").headD low

private def overlapRulesFromCol (col2 : String) : Array String := Id.run do
  let mut out : Array String := #[]
  for r in extractBacktickSpans col2 do
    if !out.contains r then out := out.push r
  return out

private def normOverlapRule (s : String) : String :=
  let s1 := if s.startsWith "Elements.Tacit." then String.ofList (s.toList.drop 15) else s
  let s2 := if s1.startsWith "Elements." then String.ofList (s1.toList.drop 9) else s1
  if s2.startsWith "Tacit." then String.ofList (s2.toList.drop 6) else s2

def computeOverlapRowDigest (cols : List String) : String :=
  let trimmed := cols.map (fun c => wsCollapse (trimStr c))
  let canon := String.intercalate "|" trimmed
  "sha256:" ++ String.ofList ((Base.Sha256.digest canon.toUTF8).toList.take 16)

private def splitMdTableCells (trimmedLine : String) : List String := Id.run do
  let cs := trimmedLine.toList.toArray
  let mut lo := 0
  let mut hi := cs.size
  if lo < hi && cs[lo]! == '|' then
    lo := lo + 1
  if lo < hi && cs[hi - 1]! == '|' then
    let escaped := hi >= lo + 2 && cs[hi - 2]! == '\\'
    if !escaped then
      hi := hi - 1
  let mut cells : Array String := #[]
  let mut cur : Array Char := #[]
  let mut inCode := false
  let mut i := lo
  while i < hi do
    let c := cs[i]!
    if c == '\\' && i + 1 < hi && cs[i + 1]! == '|' && !inCode then
      cur := cur.push '|'
      i := i + 2
    else if c == '`' then
      inCode := !inCode
      cur := cur.push c
      i := i + 1
    else if c == '|' && !inCode then
      cells := cells.push (String.ofList cur.toList)
      cur := #[]
      i := i + 1
    else
      cur := cur.push c
      i := i + 1
  cells := cells.push (String.ofList cur.toList)
  return cells.toList

private def isMdTableSepRow (cells : List String) : Bool :=
  !cells.isEmpty && cells.all fun c =>
    let t := trimStr c
    !t.isEmpty && t.toList.any (· == '-') && t.toList.all fun ch => ch == '-' || ch == ':' || ch == ' '

private def isMdOverlapHeaderRow (cells : List String) : Bool :=
  match cells with
  | c0 :: _ =>
    let low := (trimStr c0).toLower
    low == "proposition" || low == "unit" || low == "propositions" || low == "units"
  | [] => false

private def overlapRowContentHash (cells : List String) : String :=
  let norm := String.intercalate "|" (cells.map fun c => wsCollapse (trimStr c))
  String.ofList ((Base.Sha256.digest norm.toUTF8).toList.take 12)

def parseOverlapsCatalogue (tree : System.FilePath) : IO (Bool × Array OverlapRow × Array OverlapParseError) := do
  let p := tree / "docs/reports/overlaps.md"
  if !(← isRegularFile p) then return (false, #[], #[])
  let .ok txt ← readUtf8File p
    | return (false, #[], #[{ key := "malformed_row:read_error", msg := "cannot read docs/reports/overlaps.md" }])
  let mut rows : Array OverlapRow := #[]
  let mut parseErrs : Array OverlapParseError := #[]
  let mut on := false
  let mut sawHeading := false
  let mut inFence := false
  let mut rowIdx : Nat := 0
  for rawLine in (txt.replace "\r\n" "\n").splitOn "\n" do
    let line := trimStr rawLine
    if line.startsWith "```" || line.startsWith "~~~" then
      inFence := !inFence
      continue
    if inFence then continue
    if line.startsWith "## Current overlaps" then
      on := true; sawHeading := true; continue
    if on && line.startsWith "## " && !line.startsWith "## Current" then break
    if on && line.contains '|' then
      let cells := splitMdTableCells line
      if isMdTableSepRow cells || isMdOverlapHeaderRow cells then
        continue
      rowIdx := rowIdx + 1
      let rowHash := overlapRowContentHash cells
      if cells.length < 3 then
        parseErrs := parseErrs.push {
          key := s!"malformed_row:few_cells:{rowHash}"
          msg := s!"malformed overlap row #{rowIdx}: expected at least 3 cells, got {cells.length}"
        }
        continue
      let col0 := cells[0]!
      let refs := extractOverlapRefs col0
      if refs.isEmpty then
        parseErrs := parseErrs.push {
          key := s!"malformed_row:no_ref:{rowHash}"
          msg := s!"malformed overlap row #{rowIdx}: no proposition ref in first cell '{trimStr col0}'"
        }
        continue
      let refAnchor := String.intercalate "+" (sortStrs refs).toList
      let rules := overlapRulesFromCol cells[1]!
      if rules.isEmpty then
        parseErrs := parseErrs.push {
          key := s!"malformed_row:no_rule:{refAnchor}:{rowHash}"
          msg := s!"malformed overlap row #{rowIdx}: no backticked rule in second cell '{trimStr cells[1]!}'"
        }
        continue
      let ruleAnchor := String.intercalate "+" (sortStrs (rules.map normOverlapRule)).toList
      let kindPrefix := overlapKindFromCol cells[2]!
      if kindPrefix.isEmpty then
        parseErrs := parseErrs.push {
          key := s!"malformed_row:empty_kind:{refAnchor}:{ruleAnchor}:{rowHash}"
          msg := s!"malformed overlap row #{rowIdx}: empty kind in third cell"
        }
        continue
      let auditCol := if cells.length >= 5 then trimStr cells[4]! else ""
      let rowDigest := computeOverlapRowDigest cells
      let rowId := refAnchor ++ ":" ++ ruleAnchor ++ ":" ++ kindPrefix
      rows := rows.push { rowId, rowDigest, line := rawLine, refs, rules, kindPrefix, auditCol }
  return (sawHeading, rows, parseErrs)

/-- The Heath page-text store. E1 (hole 2): the tree's own `heath-pages/` or `heath-1908-pages/` stands in for a
    missing `--heath` only when `allowTreeFallback` is passed, which only a fixture run does (through
    `resolveOutsideInputs`); the default never reads Heath's text from the tree it judges. -/
def loadHeathTextStore (tree : System.FilePath) (heathOpt? : Option System.FilePath)
    (allowTreeFallback : Bool := false) :
    IO (Except String HeathTextStore) := do
  let dir? ← match heathOpt? with
    | some d =>
      if !(← isPathDir d) then return .error s!"not a directory (--heath): {d}"
      pure (some d)
    | none =>
      if !allowTreeFallback then pure none
      else if ← isPathDir (tree / "heath-pages") then pure (some (tree / "heath-pages"))
      else if ← isPathDir (tree / "heath-1908-pages") then pure (some (tree / "heath-1908-pages"))
      else pure none
  let some dir := dir? | return .ok {}
  let xml1 := dir / "ia/thirteenbookseu02heibgoog_djvu.xml"
  let xml2 := dir / "ia/thirteenbookseu00heibgoog_djvu.xml"
  let mut hasXml1 := false
  let mut vol1Xml : Array String := #[]
  if ← isRegularFile xml1 then
    hasXml1 := true
    vol1Xml := parseDjVuPages (← IO.FS.readBinFile xml1)
  let mut hasXml2 := false
  let mut vol2Xml : Array String := #[]
  if ← isRegularFile xml2 then
    hasXml2 := true
    vol2Xml := parseDjVuPages (← IO.FS.readBinFile xml2)
  return .ok { dir? := some dir, vol1Xml, vol2Xml, hasXml1, hasXml2 }

def readHeathPageText? (store : HeathTextStore) (vol page : Nat) : IO (Option String) := do
  let some dir := store.dir? | return none
  let cands := #[
    dir / s!"vol{vol}/p{pad3 page}.txt",
    dir / s!"vol{vol}/p{page}.txt"
  ]
  for cand in cands do
    if ← isRegularFile cand then
      match ← readUtf8File cand with
      | .ok txt => return some txt
      | .error _ => pure ()
  if vol == 1 && store.hasXml1 then
    let leaf := page + 20
    if h : leaf < store.vol1Xml.size then
      return some store.vol1Xml[leaf]
  if vol == 2 && store.hasXml2 then
    let leaf := page + 12
    if h : leaf < store.vol2Xml.size then
      return some store.vol2Xml[leaf]
  return none

/-- True when the store can yield page text: a `vol<N>/p<page>.txt` file, or an Internet Archive DjVu XML.
    A folder of page images alone is not a text store (E15 delta 1). -/
def heathStoreHasText (store : HeathTextStore) : IO Bool := do
  if store.hasXml1 || store.hasXml2 then return true
  let some dir := store.dir? | return false
  if !(← isPathDir dir) then return false
  let rels ← walkRegularFiles dir [".git", ".lake", ".v1-work"]
  return rels.any fun rel =>
    match rel.splitOn "/" with
    | [v, p] => v.startsWith "vol" && p.startsWith "p" && p.endsWith ".txt"
    | _ => false

private def pushUniqueStr (arr : Array String) (s : String) : Array String :=
  if arr.contains s then arr else arr.push s

/-- Each node's own files, and each file's owning nodes (file level; no build). E1: public; skips `.v1-inputs/`. -/
def resolveNodeFiles (tree : System.FilePath) (units : Array BookIUnit) :
    IO (Std.HashMap String (Array String) × Std.HashMap String (Array String)) := do
  let allFiles ← walkRegularFiles tree (defaultSkipDirs ++ [".v1-inputs"]) checkerRootSkipDirs
  -- bz begin
  -- The new audit owns every shared Lean file, including source data beneath
  -- cache-like directory names inside Elements.
  let elements ← elementsLeanFiles tree
  let allFiles := elements.foldl
    (fun fs rel => if fs.contains rel then fs else fs.push rel) allFiles
  -- bz end
  let graphOpt? ← do
    match ← readTreeUtf8 tree "units/units.json" with
    | .error _ => pure none
    | .ok txt =>
      match Verify.JValue.parse txt with
      | .error _ => pure none
      | .ok jv => pure (Verify.Graph.parse jv).toOption

  let mut nodeFiles : Std.HashMap String (Array String) := {}
  let addNF := fun (m : Std.HashMap String (Array String)) (nd rel : String) =>
    let canon := (canonTreeRelPath rel).toOption.getD rel
    m.insert nd (pushUniqueStr (m.getD nd #[]) canon)

  let mut unitOwnedFiles : Std.HashSet String := {}
  for u in units do
    let nn := pad2 u.num
    let mut m := nodeFiles
    -- Always seed canonical unit files so missing ones appear in digests
    m := addNF m s!"text:{u.short}" s!"heath/I/{nn}.md"
    m := addNF m s!"proof:{u.short}" s!"Elements/BookI/Prop{nn}.lean"
    m := addNF m s!"proof:{u.short}" s!"review/I/{nn}.toml"
    m := addNF m s!"record:{u.short}" s!"review/I/{nn}.toml"
    m := addNF m s!"page:{u.short}" s!"book/I/{nn}.md"
    m := addNF m s!"commentary:{u.short}" s!"mishnah/I/{nn}.md"
    m := addNF m s!"commentary:{u.short}" s!"reading/I/{nn}.md"

    let vUnit? := graphOpt?.bind fun g =>
      (g.units.find? (fun vu => vu.short == u.short || vu.id == s!"release/edition/book-I/{u.short}"))
    for rel in allFiles do
      let claimed := match vUnit? with
        | some vu => vu.claims rel
        | none => false
      let viewed := match graphOpt? with
        | some g =>
          if rel.startsWith "book/I/" then
            match (g.viewUnit rel).toOption with
            | some (some vid) => vUnit?.any (fun vu => vu.id == vid)
            | _ => false
          else false
        | none => false
      let figMatch := rel.startsWith "figures/I/" &&
        (rel == s!"figures/I/{nn}.svg" || (rel.startsWith s!"figures/I/{nn}-" && rel.endsWith ".svg"))
      -- bz begin
      if (claimed || viewed || figMatch) && !isBookZero rel then
      -- bz end
        unitOwnedFiles := unitOwnedFiles.insert rel
        let targetNode :=
          if rel.startsWith "heath/I/" then s!"text:{u.short}"
          else if rel.startsWith "Elements/BookI/" || rel.endsWith ".lean" then s!"proof:{u.short}"
          else if rel.startsWith "review/I/" || rel.endsWith ".toml" then s!"record:{u.short}"
          else if rel.startsWith "book/I/" then s!"page:{u.short}"
          else if rel.startsWith "figures/I/" || rel.endsWith ".svg" then s!"figures:{u.short}"
          else if rel.startsWith "mishnah/I/" || rel.startsWith "reading/I/" || rel.endsWith ".md" then s!"commentary:{u.short}"
          else s!"record:{u.short}"
        m := addNF m targetNode rel
    nodeFiles := m

  let mut m := nodeFiles
  for rel in #["Certificate/axioms.lock", "Certificate/ReleaseI.lean", "Certificate/Facts.lean", "Elements.lean"] do
    m := addNF m "foundations" rel
  for rel in allFiles do
    -- bz begin
    if isBookZero rel then
      m := addNF m "bookzero" rel
    -- bz end
    else if rel.startsWith "Elements/" && rel.endsWith ".lean" && rel != "Elements/Companions.lean" && !unitOwnedFiles.contains rel then
      if !(rel.startsWith "Elements/BookII/" || rel.startsWith "Elements/BookIII/") then
        m := addNF m "foundations" rel

  for rel in #["docs/reports/overlaps.md", "Audit.lean"] do
    m := addNF m "overlaps" rel
  for rel in allFiles do
    if rel.startsWith "Audit/" then
      m := addNF m "overlaps" rel

  m := addNF m "companions" "Elements/Companions.lean"
  m := addNF m "certificate" "CERTIFICATE.md"
  m := addNF m "graph" "GRAPH.md"
  m := addNF m "axioms-doc" "AXIOMS.md"
  for rel in #["book/I/index.md", "book/I/front.md", "mishnah/intro/I.md", "units/units.json"] do
    m := addNF m "index" rel
  for rel in allFiles do
    if rel.startsWith "book/I/" && !unitOwnedFiles.contains rel then
      if let some g := graphOpt? then
        if let .ok (some vid) := g.viewUnit rel then
          if vid == "release/edition/book-I" then
            m := addNF m "index" rel

  -- Selection and selected release documents are inputs to the index link edge (FIX6C, moved with the resolver).
  m := addNF m "index" "MANIFEST.tsv"
  if let .ok manifested ← bookIManifestMdRels tree then
    for rel in manifested do
      if !m.toList.any (fun (_, fs) => fs.contains rel) then
        m := addNF m "index" rel

  let mut finalNodeFiles : Std.HashMap String (Array String) := {}
  let mut fileToNodes : Std.HashMap String (Array String) := {}
  for (nd, fs) in m.toList do
    let sorted := sortStrs fs
    finalNodeFiles := finalNodeFiles.insert nd sorted
    for rel in sorted do
      fileToNodes := fileToNodes.insert rel (pushUniqueStr (fileToNodes.getD rel #[]) nd)
  return (finalNodeFiles, fileToNodes)

/-! ## E1: the RFC 3339 time of `--at` and of `AUTHORITY.toml` rulings (holes 4 and 14) -/

/-- An instant. `nanos` keeps its old field name; its exact subsecond value is now
    `nanos / 10^fractionDigits`. The default preserves existing nanosecond constructors. -/
structure Instant where
  secs : Int
  nanos : Nat
  fractionDigits : Nat := 9
  deriving Repr, BEq, Inhabited

def Instant.le (a b : Instant) : Bool :=
  a.secs < b.secs || (a.secs == b.secs &&
    a.nanos * 10 ^ b.fractionDigits <= b.nanos * 10 ^ a.fractionDigits)

private def digitsNat? (s : String) : Option Nat :=
  if !s.isEmpty && s.toList.all Char.isDigit then s.toNat? else none

private def isLeapYear (y : Nat) : Bool := (y % 4 == 0 && y % 100 != 0) || y % 400 == 0

private def daysInMonth (y m : Nat) : Nat :=
  match m with
  | 1 | 3 | 5 | 7 | 8 | 10 | 12 => 31
  | 4 | 6 | 9 | 11 => 30
  | 2 => if isLeapYear y then 29 else 28
  | _ => 0

/-- Days from 1970-01-01 to the civil date (proleptic Gregorian). -/
private def daysFromCivil (y m d : Nat) : Int :=
  let y' : Int := if m <= 2 then (y : Int) - 1 else (y : Int)
  let era : Int := (if y' >= 0 then y' else y' - 399) / 400
  let yoe : Int := y' - era * 400
  let mp : Int := ((m : Int) + 9) % 12
  let doy : Int := (153 * mp + 2) / 5 + (d : Int) - 1
  let doe : Int := yoe * 365 + yoe / 4 - yoe / 100 + doy
  era * 146097 + doe - 719468

/-- The authority time profile: RFC 3339 with seconds 00..59 and an offset. Fractions are compared exactly.
    Leap seconds are refused, rather than silently normalized into an unrelated ordinary second. -/
def parseRfc3339 (s : String) : Option Instant := do
  let cs := s.toList.toArray
  if cs.size < 20 then none
  let sub := fun (a b : Nat) => String.ofList (cs.extract a b).toList
  if cs[4]! != '-' || cs[7]! != '-' || (cs[10]! != 'T') || cs[13]! != ':' || cs[16]! != ':' then none
  let y ← digitsNat? (sub 0 4)
  let mo ← digitsNat? (sub 5 7)
  let d ← digitsNat? (sub 8 10)
  let h ← digitsNat? (sub 11 13)
  let mi ← digitsNat? (sub 14 16)
  let se ← digitsNat? (sub 17 19)
  if mo < 1 || mo > 12 || d < 1 || d > daysInMonth y mo || h > 23 || mi > 59 || se > 59 then none
  let mut i := 19
  let mut nanos := 0
  let mut fractionDigits := 9
  if i < cs.size && cs[i]! == '.' then
    let start := i + 1
    let mut j := start
    while j < cs.size && cs[j]!.isDigit do j := j + 1
    if j == start then none
    let frac := sub start j
    nanos := frac.toNat!
    fractionDigits := frac.length
    i := j
  if i >= cs.size then none
  let offSecs : Int ←
    if cs[i]! == 'Z' then
      if i + 1 != cs.size then none
      pure 0
    else if cs[i]! == '+' || cs[i]! == '-' then
      if i + 6 != cs.size || cs[i + 3]! != ':' then none
      let oh ← digitsNat? (sub (i + 1) (i + 3))
      let om ← digitsNat? (sub (i + 4) (i + 6))
      if oh > 23 || om > 59 then none
      let v : Int := (oh * 3600 + om * 60 : Nat)
      pure (if cs[i]! == '-' then -v else v)
    else none
  let secs : Int := daysFromCivil y mo d * 86400 + (h * 3600 + mi * 60 + se : Nat) - offSecs
  return { secs, nanos, fractionDigits }

/-! ## E1: the inputs from outside the tree, one resolver (hole 2, hole 14) -/

/-- The flags as given. `none`: not given. In a fixture run (`fixtureMode`) an input not given is read from
    `<fixture>/.v1-inputs/{heath,evidence,policy}/` and `<fixture>/.v1-inputs/flags.toml` (`at`, `release`). -/
structure InputOpts where
  heath? : Option System.FilePath := none
  evidence? : Option System.FilePath := none
  policy? : Option System.FilePath := none
  at? : Option String := none
  /-- E1 (hole 14): the CLI's `--release`; `none` when not given (fixture value, then `v1`). -/
  release? : Option String := none
  /-- Explicitly absent inputs, including default/fixture sources. Used by --base-no-{heath,evidence,policy,at}. -/
  absentInputs : Array String := #[]
  fixtureMode : Bool := false
  timeoutMs? : Option Nat := none
  stepTimeouts : StepTimeouts := {}
  deriving Inhabited

/-- What the resolver decided. -/
structure OutsideInputs where
  heathDir? : Option System.FilePath := none
  evidence? : Option System.FilePath := none
  policy? : Option System.FilePath := none
  at? : Option String := none
  release : String := "v1"
  fixtureMode : Bool := false
  deriving Inhabited

private def realStr (p : System.FilePath) : IO String := do
  let r ← IO.FS.realPath p
  let s := r.toString
  return if s.length > 1 && s.endsWith "/" then String.ofList s.toList.dropLast else s

private def isUnder (parent child : String) : Bool :=
  child == parent || child.startsWith (if parent == "/" then "/" else parent ++ "/")

/-- Trust containment includes the candidate's `v1/`. Excluding that directory from a tree hash does not make
    candidate-supplied policy trusted by a separately installed checker. -/
def inJudgedTree (tree p : System.FilePath) : IO Bool := do
  let rt ← realStr tree
  let rp ← realStr p
  return isUnder rt rp

/-- The running checker's installation folder: the nearest folder above the binary holding `chain/LINKS.toml`. -/
def checkerInstallRoot? : IO (Option System.FilePath) := do
  let app ← try IO.appPath catch _ => return none
  let mut cur? := app.parent
  for _ in [0:5] do
    let some d := cur? | return none
    if ← isRegularFile (d / "chain/LINKS.toml") then return some d
    cur? := d.parent
  return none

private def resolveDirInput (tree : System.FilePath) (label : String) (given? : Option System.FilePath)
    (fixtureMode : Bool) (fixtureDflt? : Option System.FilePath) :
    IO (Except String (Option System.FilePath)) := do
  match given? with
  | some d =>
    if !(← isPathDir d) then return .error s!"{label}: not a directory: {d}"
    if !fixtureMode then
      try
        if (← inJudgedTree tree d) || (← inJudgedTree d tree) then
          return .error s!"{label} {d} lies inside the tree being judged or contains it; a production run reads it only from outside the tree"
        -- Validate root aliases; reject internal links rather than let the reader and digester disagree.
        let resolved ← IO.FS.realPath d
        for (rel, kind) in ← walkTreeEntries resolved [] [] do
          if kind != .file then
            return .error s!"{label}: unsupported entry {rel} (symlink or special file)"
        return .ok (some d)
      catch e => return .error s!"{label}: cannot validate input directory {d}: {e}"
    return .ok (some d)
  | none =>
    match fixtureDflt? with
    | some dflt => if fixtureMode && (← isPathDir dflt) then return .ok (some dflt) else return .ok none
    | none => return .ok none

/-- E1 (holes 2 and 14): the one resolver of every input from outside the tree, used by `CoreIn.load`
    (`v1 control`), `buildChainCtx` (`v1 chain`, head and base) and the harness alike.
    - Production (`fixtureMode = false`): an input comes only from its flag; `--policy` not given is the running
      checker's own `policy/` (`checkerInstallRoot?`), if it has one. A resolved directory inside the judged tree
      (symlinks resolved; `inJudgedTree`) is a bad input of the whole run. Nothing is read from `.v1-inputs/`, and
      Heath's text is never read from the tree.
    - Fixture (`fixtureMode = true`): a flag not given is read from `<tree>/.v1-inputs/<x>/`; Heath's text may also
      come from the tree's `heath-pages/` or `heath-1908-pages/` (the old fixtures).
    - `--at` and `--release`: the flag, else (fixture only) `.v1-inputs/flags.toml`, else none and `v1`. An `--at`
      that is not RFC 3339 with an offset is a bad input. -/
def resolveOutsideInputs (tree : System.FilePath) (o : InputOpts) : IO (Except String OutsideInputs) := do
  let inputsDir := tree / ".v1-inputs"
  let fx := o.fixtureMode
  for (name, given) in #[("--heath", o.heath?.isSome), ("--evidence", o.evidence?.isSome),
      ("--policy", o.policy?.isSome), ("--at", o.at?.isSome)] do
    if o.absentInputs.contains name && given then return .error s!"{name}: both provided and explicitly absent"
  for name in o.absentInputs do
    if !(#["--heath", "--evidence", "--policy", "--at"].contains name) then
      return .error s!"unknown absent input: {name}"
  let resolve := fun name given dflt =>
    if o.absentInputs.contains name then pure (.ok none)
    else resolveDirInput tree name given fx dflt
  let heathDir? ← match ← resolve "--heath" o.heath? (some (inputsDir / "heath")) with
    | .ok d => pure d
    | .error e => return .error e
  let heathDir? ← if heathDir?.isSome || !fx || o.absentInputs.contains "--heath" then pure heathDir? else
    if ← isPathDir (tree / "heath-pages") then pure (some (tree / "heath-pages"))
    else if ← isPathDir (tree / "heath-1908-pages") then pure (some (tree / "heath-1908-pages"))
    else pure none
  let evidence? ← match ← resolve "--evidence" o.evidence? (some (inputsDir / "evidence")) with
    | .ok d => pure d
    | .error e => return .error e
  let policyGiven? ← if o.policy?.isSome || fx || o.absentInputs.contains "--policy" then pure o.policy? else do
    match ← checkerInstallRoot? with
    | some root => if ← isPathDir (root / "policy") then pure (some (root / "policy")) else pure none
    | none => pure none
  let policy? ← match ← resolve "--policy" policyGiven? (some (inputsDir / "policy")) with
    | .ok d => pure d
    | .error e => return .error e
  let mut at? := o.at?
  let mut release? := o.release?
  if fx then
    let flagsP := inputsDir / "flags.toml"
    if ← isRegularFile flagsP then
      match ← readUtf8File flagsP with
      | .error e => return .error s!"{flagsP}: {e}"
      | .ok txt =>
        match parseTomlStr txt with
        | .error e => return .error s!"{flagsP}: {e}"
        | .ok doc =>
          if at?.isNone && !o.absentInputs.contains "--at" then at? := valFieldStr? doc "at"
          if release?.isNone then release? := valFieldStr? doc "release"
  if let some a := at? then
    if (parseRfc3339 a).isNone then
      return .error s!"--at '{a}' is not an RFC 3339 time with seconds and an offset"
  return .ok { heathDir?, evidence?, policy?, at?, release := release?.getD "v1", fixtureMode := fx }

/-! ## E1: the evidence and policy nodes (hole 7; INTERFACE part 9)

Digest-only nodes: no edge reads them yet, so they are not graph nodes and never change the release's connectivity.
`v1 chain --base` compares their digests beside the graph's (a `TOUCHED` line each), so a change of the outside inputs
between two runs is seen before the first edge that reads them exists. -/

/-- The owner of a packet file (a path relative to `--evidence`): the longest matching prefix; `evidence` catches the
    rest. Unit nodes use the template spelling of part 9 (`readfolder:I.1`, `read:I.1:claude`). -/
def packetNodeOf (units : Array BookIUnit) (rel : String) : String := Id.run do
  let mut rules : Array (String × String) := #[
    ("release/", "release-inputs"), ("release/cut/", "cut:I"), ("release/public-before/", "public-before"),
    ("cutover/", "cutover"), ("process/", "process"),
    ("reads/GATE.md", "rubric"), ("reads/rubric/", "rubric"),
    ("reads/READ-SET-book-I.txt", "readfolder:I"), ("reads/folders/book-I/", "readfolder:I"),
    ("reads/book/", "wholebook:I"),
    -- bz begin
    ("reads/bookzero/", "bookzero-audit"),
    -- bz end
    ("reads/FINDINGS.tsv", "findings:I"), ("reads/findings/", "findings:I")
  ]
  for u in units do
    rules := rules ++ #[
      (s!"reads/read-sets/{u.short}.txt", s!"readfolder:{u.short}"), (s!"reads/folders/{u.short}/", s!"readfolder:{u.short}"),
      (s!"reads/gates/claude/{u.short}.", s!"read:{u.short}:claude"), (s!"reads/history/claude/{u.short}/", s!"read:{u.short}:claude"),
      (s!"reads/gates/astra/{u.short}.", s!"read:{u.short}:astra"), (s!"reads/history/astra/{u.short}/", s!"read:{u.short}:astra")
    ]
  let mut best := "evidence"
  let mut bestLen := 0
  for (pre, nd) in rules do
    let hit := if pre.endsWith "/" || pre.endsWith "." then rel.startsWith pre else rel == pre
    if hit && pre.length > bestLen then
      best := nd
      bestLen := pre.length
  return best

/-- The packet's node names for these units (every node of part 9 that holds packet files). -/
def packetNodeNames (units : Array BookIUnit) : Array String := Id.run do
  let mut out := #["evidence", "release-inputs", "cut:I", "public-before", "cutover", "process", "rubric",
    -- bz begin
    "readfolder:I", "wholebook:I", "findings:I", "bookzero-audit"]
    -- bz end
  for u in units do
    out := out ++ #[s!"readfolder:{u.short}", s!"read:{u.short}:claude", s!"read:{u.short}:astra"]
  return out

/-- Relative paths hashed for the `checker` node (INTERFACE part 9): the running checker's Lean sources,
    `chain/CONTROLS.toml`, and `chain/LINKS.toml`. -/
def checkerSourceFiles (root : System.FilePath) : IO (Array String) := do
  if !(← isPathDir root) then return #[]
  let all ← walkRegularFiles root [".git", ".lake", ".v1-work", ".test-work", ".control-work", "testdata"]   -- I1 step 49: .control-work (W08 review N5)
  let picked := all.filter fun rel =>
    rel.endsWith ".lean" || rel == "chain/CONTROLS.toml" || rel == "chain/LINKS.toml"
  return sortStrs picked

/-- SHA-256 over the running checker's Lean sources, `chain/CONTROLS.toml`, and `chain/LINKS.toml`.
    Returns `"absent"` if the folder is missing or holds none of those files (fail closed). -/
def computeCheckerDigest (root : System.FilePath) : IO String := do
  let rels ← checkerSourceFiles root
  if rels.isEmpty then return "absent"
  let mut buf := ByteArray.empty
  for rel in rels do
    let bytes ← IO.FS.readBinFile (root / rel)
    buf := buf ++ rel.toUTF8 ++ ByteArray.mk #[0] ++ bytes ++ ByteArray.mk #[0]
  return Base.Sha256.digest buf

/-- True when a tree-relative path belongs to the `public-docs` node (INTERFACE part 9):
    `README.md`, `NOTICE`, `CITATION.cff`, `RELEASE-NOTES.md`, or `docs/**` except `docs/reports/overlaps.md`. -/
def isPublicDocsFile (rel : String) : Bool :=
  rel == "README.md" || rel == "NOTICE" || rel == "CITATION.cff" || rel == "RELEASE-NOTES.md" ||
    (rel.startsWith "docs/" && rel != "docs/reports/overlaps.md")

/-- Digest entries for the `public-docs` node of a tree (kept in `ChainCtx.inputDigests` until an edge reads it). -/
def publicDocsDigests (tree : System.FilePath) : IO (Array (String × String)) := do
  if !(← isPathDir tree) then return #[]
  -- Scope the walk to the declared inputs. A cache-like name inside docs/ is
  -- still public documentation, not checker work to exclude from its digest.
  let mut rels : Array String := #[]
  for rel in #["README.md", "NOTICE", "CITATION.cff", "RELEASE-NOTES.md"] do
    if ← isRegularFile (tree / rel) then rels := rels.push rel
  if ← isPathDir (tree / "docs") then
    for (rel, kind) in ← walkTreeEntries (tree / "docs") [] [] true do
      if kind == .file && isPublicDocsFile ("docs/" ++ rel) then
        rels := rels.push ("docs/" ++ rel)
  rels := sortStrs rels
  let mut out : Array (String × String) := #[]
  for rel in rels do
    out := out.push (rel, Base.Sha256.digest (← IO.FS.readBinFile (tree / rel)))
  return out

/-- Digests of the `evaluation`, `policy`, `checker`, packet, and (when a tree is given) `public-docs` nodes:
    each file under its key (`policy/<rel>`, `evidence/<rel>`, `<rel>`), `checker:v1_sha256`, and
    `policy:source` / `evidence:source` present or absent. -/
def inputNodeDigests (units : Array BookIUnit) (oi : OutsideInputs)
    (checkerRoot? : Option System.FilePath := none)
    (tree? : Option System.FilePath := none) :
    IO (Std.HashMap String (Array (String × String))) := do
  let mut m : Std.HashMap String (Array (String × String)) := {}
  m := m.insert "evaluation" #[("evaluation:at", oi.at?.getD "absent"), ("evaluation:release", oi.release)]
  let chkDig ← match checkerRoot? with
    | some cr => computeCheckerDigest cr
    | none => pure "absent"
  m := m.insert "checker" #[("checker:v1_sha256", chkDig)]
  match oi.policy? with
  | none => m := m.insert "policy" #[("policy:source", "absent")]
  | some pd =>
    let mut es : Array (String × String) := #[("policy:source", "present")]
    -- These are outside inputs, not a checker work tree: cache-named directories and metadata are data too.
    for (rel, kind) in ← walkTreeEntries pd [] [] true do
      if kind != .file then continue
      es := es.push (s!"policy/{rel}", Base.Sha256.digest (← IO.FS.readBinFile (pd / rel)))
    m := m.insert "policy" es
  let src := if oi.evidence?.isSome then "present" else "absent"
  for nd in packetNodeNames units do
    m := m.insert nd #[("evidence:source", src)]
  if let some ed := oi.evidence? then
    for (rel, kind) in ← walkTreeEntries ed [] [] true do
      if kind != .file then continue
      let nd := packetNodeOf units rel
      m := m.insert nd ((m.getD nd #[]).push (s!"evidence/{rel}", Base.Sha256.digest (← IO.FS.readBinFile (ed / rel))))
  if let some t := tree? then
    m := m.insert "public-docs" (← publicDocsDigests t)
    -- bz begin
    -- Graph input digests override raw file digests at the chain's existing merge.
    -- Keep the other foundations entries and add one code-form entry per Book Zero file.
    let (nf, _) ← resolveNodeFiles t units
    let mut entries : Array (String × String) := #[]
    for rel in nf.getD "foundations" #[] do
      let dig ← match ← readUtf8File (t / rel) with
        | .ok _ => pure (Base.Sha256.digest (← IO.FS.readBinFile (t / rel)))
        | .error _ => pure "absent"
      entries := entries.push (rel, dig)
    for rel in nf.getD "bookzero" #[] do
      let dig ← match ← readUtf8File (t / rel) with
        | .ok s => pure (Base.Sha256.digest (((codeForm s).toOption.getD s).toUTF8))
        | .error _ => pure "absent"
      entries := entries.push ("zero:" ++ rel, dig)
    m := m.insert "foundations" entries
    -- bz end
  return m

end V1.Chain

namespace V1.Chain

/-- E1 (hole 7): the nodes among `nodes` whose digest entries differ between two runs, with the keys that differ
    (the same comparison `v1 chain --base` makes for graph nodes). -/
def diffDigestNodes (base head : Std.HashMap String (Array (String × String))) (nodes : Array String) :
    Array (String × Array String) := Id.run do
  let mut out : Array (String × Array String) := #[]
  for nd in nodes do
    if !base.contains nd && !head.contains nd then continue
    let bList := base.getD nd #[("__node__", "absent")]
    let hList := head.getD nd #[("__node__", "absent")]
    let mut bMap : Std.HashMap String String := {}
    let mut hMap : Std.HashMap String String := {}
    let mut ks : Array String := #[]
    for (k, v) in bList do
      bMap := bMap.insert k v
      if !ks.contains k then ks := ks.push k
    for (k, v) in hList do
      hMap := hMap.insert k v
      if !ks.contains k then ks := ks.push k
    let changed := ks.filter fun k => bMap[k]? != hMap[k]?
    if !changed.isEmpty then out := out.push (nd, changed)
  return out

end V1.Chain
