import V1.Controls.Core
import V1.Controls.Adapt
import V1.Controls.Shared.TreeInputs
import Verify.Model

namespace V1.Controls.A41
open V1 V1.Chain V1.Controls

/-! ## Core -/

-- TWIN of A28.lean, A23.lean `safeKeys` (ADAPT E-d; MERGE-RULES M6: one shared place at the next interface change).
/-- A backstop: re-anchor only an offending segment (`hashAnchor`), never the whole key. -/
private def safeKeys (o : CoreOut) : CoreOut :=
  { o with findings := o.findings.map fun f =>
      if (keyLint f.key).isNone then f else
        match f.key.splitOn ":" with
        | cause :: anchors =>
          let fixA := fun (a : String) => if (anchorForm? a).isSome then a else hashAnchor a
          { key := mkKey (if isCauseName cause then cause else "input_malformed") (anchors.map fixA)
            msg := f.msg ++ s!" (anchor {f.key})" }
        | [] => f }

/-- A tree path as one key anchor: itself, or `hashAnchor` of the whole path when it holds `:` or has no anchor form
    (hashed before the key is joined, ADAPT E-d; e.g. `figures/I/01-idea:0:x.svg`). -/
private def pathAnchor (p : String) : String :=
  let q := if p.contains '/' then p else "./" ++ p
  if q.contains ':' || (anchorForm? q).isNone then hashAnchor p else q

private def readDeclaredAt (inp : CoreIn) (rel : String) : IO (Except Finding String) := do
  match ← inp.readDeclared rel with
  | .ok txt => return .ok txt
  | .error f => return .error { f with key := mkKey (keyCause f.key) [pathAnchor rel], msg := rel ++ ": " ++ f.msg }

/-- ADAPT A-41 item 3: the first non-blank line (the insertion check puts a blank line before a declared input). -/
private def firstLine (s : String) : String :=
  ((s.splitOn "\n").find? (fun l => !(trimStr l).isEmpty)).getD ""

structure Source where
  figure : String
  unitName : String
  kind : String
  vol : Nat
  page : Nat
  leaf : String
  crop : String
  sourceSha : String
  svgSha : String
  deriving Inhabited
private def sourcesRel := "figures/I/SOURCES.tsv"
private def digest (s : String) : Bool := s.length == 64 && s.toList.all (fun c => c.isDigit || ('a' <= c && c <= 'f'))
private def safeFigure (s : String) : Bool := s.startsWith "figures/I/" && s.endsWith ".svg" && !(s.splitOn "/").contains ".." && !s.contains '\\'
private def parseSources (s : String) : Except String (Array Source) := do
  let lines := ((s.replace "\r\n" "\n").splitOn "\n").filter (fun l => !(trimStr l).isEmpty)
  if lines.headD "" != "figure\tunit\tkind\tvol\tpage\tleaf\tcrop\tsource_sha256\tsvg_sha256" then throw "wrong TSV header"
  if lines.length < 2 then throw "zero source rows"
  let mut rows := #[]
  for l in lines.tail! do
    let cs := (l.splitOn "\t").toArray
    if cs.size != 9 then throw "source row must have nine columns"
    if !safeFigure cs[0]! || !cs[1]!.startsWith "I." || !(#["euclid", "own"].contains cs[2]!) || !digest cs[8]! then throw "bad figure path, unit, kind or SVG digest"
    let own := cs[2]! == "own"
    if own then
      if (cs.extract 3 8).any (· != "-") then throw "own figure must have no Heath source fields"
    else
      if cs[3]!.toNat?.isNone || cs[4]!.toNat?.isNone || !cs[5]!.startsWith "n" || (cs[5]!.drop 1).toString.toNat?.isNone then throw "bad volume, page or scan leaf"
      if cs[3]!.toNat?.getD 0 == 0 || cs[4]!.toNat?.getD 0 == 0 then throw "zero volume or page"
      if cs[6]! != "page" then
        let box := (cs[6]!.splitOn ",").toArray
        if box.size != 4 || box.any (fun x => x.toNat?.isNone) || box[2]!.toNat?.getD 0 == 0 || box[3]!.toNat?.getD 0 == 0 then throw "bad crop box"
    rows := rows.push { figure := cs[0]!, unitName := cs[1]!, kind := cs[2]!, vol := cs[3]!.toNat?.getD 0, page := cs[4]!.toNat?.getD 0, leaf := cs[5]!, crop := cs[6]!, sourceSha := cs[7]!, svgSha := cs[8]! }
  return rows

private def loadSources (inp : CoreIn) : IO (Except Finding (Array Source)) := do
  let s ← match ← readDeclaredAt inp sourcesRel with
    | .ok s => pure s | .error f => return .error f
  if (trimStr s).isEmpty then return .error (inputEmpty sourcesRel "empty source manifest")
  match parseSources s with
  | .ok r => return .ok r | .error e => return .error (inputMalformed sourcesRel e)

-- The same read-set page selection as V1.Reads.heathPagesFor (private in the frozen layer).
private def sourcePagesRx : Base.Regex.Pattern :=
  Base.Regex.const "vol\\. (\\d) \\(Cambridge, 1908\\), pp?\\. (\\d+)(?:[–-](\\d+))?; scan lea(?:f|ves) n(\\d+)"

private def citePagesRx : Base.Regex.Pattern :=
  Base.Regex.const "vol\\.\\s*(\\d+)\\s*(?:\\([^)]*\\))?,\\s*pp?\\.\\s*(\\d+)(?:\\s*[–-]\\s*(\\d+))?((?:\\s*(?:,|and)\\s*\\d+(?:\\s*[–-]\\s*\\d+)?)*)"

private def sourcePages? (tree : System.FilePath) (n : Nat) : IO (Option (Nat × Nat × Nat)) := do
  let p := tree / s!"heath/I/{pad2 n}.md"
  if !(← isRegularFile p) then return none
  match ← readUtf8File p with
  | .error _ => return none
  | .ok txt =>
    let first := firstLine txt
    match Base.Regex.search sourcePagesRx (Base.str first) with
    | none => return none
    | some (_, m) =>
      let some v := (m.caps[0]?.join).bind (fun s => (Base.text s).toNat?) | return none
      let some p1 := (m.caps[1]?.join).bind (fun s => (Base.text s).toNat?) | return none
      let p2 := ((m.caps[2]?.join).bind (fun s => (Base.text s).toNat?)).getD p1
      return some (v, p1, p2)

private def regexFindAll (pat : Base.Regex.Pattern) (txt : String) : Array Base.Regex.Match := Id.run do
  let s := Base.str txt
  let mut out := #[]
  let mut i := 0
  while i <= s.size do
    match Base.Regex.matchAt pat s i with
    | some m =>
      out := out.push m
      i := max (i + 1) m.pos
    | none => i := i + 1
  return out

private def extractDigitsRuns (s : String) : Array Nat := Id.run do
  let mut out := #[]
  let mut cur : Array Char := #[]
  for c in s.toList do
    if c.isDigit then cur := cur.push c
    else
      if !cur.isEmpty then
        if let some n := (String.ofList cur.toList).toNat? then out := out.push n
        cur := #[]
  if !cur.isEmpty then
    if let some n := (String.ofList cur.toList).toNat? then out := out.push n
  return out

-- I1 step 26c (R622.13; the captain, 25 Nov): the read set's rule as V1.Reads has it since step 26, so a figure's
-- source page is judged against the pages the unit's readers are given. TWIN of `V1.Reads.utf8Lossy` and
-- `V1.Reads.citedPagesIn` (private in V1/Reads.lean; one shared place at the next interface change, MERGE-RULES M6);
-- the page bound and the texts are Reads' own public `heathVol1Pages`, `bookITextDirs`, `bookITextFiles`.
private def utf8Lossy (bytes : ByteArray) : String :=
  match String.fromUTF8? bytes with
  | some s => s
  | none => Id.run do
    let mut out : Array Char := #[]
    let mut i := 0
    while i < bytes.size do
      let b0 := bytes[i]!.toNat
      if b0 < 0x80 then
        out := out.push (Char.ofNat b0); i := i + 1
      else if b0 >= 0xc2 && b0 <= 0xdf && i + 1 < bytes.size then
        let b1 := bytes[i + 1]!.toNat
        if 0x80 <= b1 && b1 <= 0xbf then
          out := out.push (Char.ofNat ((b0 - 0xc0) * 64 + (b1 - 0x80))); i := i + 2
        else out := out.push '�'; i := i + 1
      else if b0 >= 0xe0 && b0 <= 0xef && i + 2 < bytes.size then
        let b1 := bytes[i + 1]!.toNat; let b2 := bytes[i + 2]!.toNat
        if 0x80 <= b1 && b1 <= 0xbf && 0x80 <= b2 && b2 <= 0xbf then
          let cp := (b0 - 0xe0) * 4096 + (b1 - 0x80) * 64 + (b2 - 0x80)
          if cp >= 0x800 && !(0xd800 <= cp && cp <= 0xdfff) then
            out := out.push (Char.ofNat cp); i := i + 3
          else out := out.push '�'; i := i + 1
        else out := out.push '�'; i := i + 1
      else if b0 >= 0xf0 && b0 <= 0xf4 && i + 3 < bytes.size then
        let b1 := bytes[i + 1]!.toNat; let b2 := bytes[i + 2]!.toNat; let b3 := bytes[i + 3]!.toNat
        if 0x80 <= b1 && b1 <= 0xbf && 0x80 <= b2 && b2 <= 0xbf && 0x80 <= b3 && b3 <= 0xbf then
          let cp := (b0 - 0xf0) * 262144 + (b1 - 0x80) * 4096 + (b2 - 0x80) * 64 + (b3 - 0x80)
          if 0x10000 <= cp && cp <= 0x10ffff then
            out := out.push (Char.ofNat cp); i := i + 4
          else out := out.push '�'; i := i + 1
        else out := out.push '�'; i := i + 1
      else out := out.push '�'; i := i + 1
    return String.ofList out.toList

private def citedPagesIn (txt : String) : Array (Nat × Nat) := Id.run do
  let mut out : Array (Nat × Nat) := #[]
  for piece in (txt.splitOn "vol.").drop 1 do
    let s := "vol." ++ String.ofList (piece.toList.take 200)
    let some m := Base.Regex.matchAt citePagesRx (Base.str s) 0 | continue
    let some v := (m.caps[0]?.join).bind (fun s => (Base.text s).toNat?) | continue
    if v != 1 && v != 2 then continue
    let some a := (m.caps[1]?.join).bind (fun s => (Base.text s).toNat?) | continue
    let b := max (((m.caps[2]?.join).bind (fun s => (Base.text s).toNat?)).getD a) a
    for p in [a : min b (a + 12) + 1] do
      out := out.push (v, p)
    if let some g4 := m.caps[3]?.join then
      for p in extractDigitsRuns (Base.text g4) do
        out := out.push (v, p)
  return out

/-- The unit's read-set pages, as V1.Reads.heathPagesFor gives them since I1 step 26 (R622.13): every printed page of
    Heath's volume 1 and every page Book I's texts cite, volume 2's among them; the same set for every unit.
    `n`, `maxProp` and `ownTexts` are kept for the caller and no longer read. -/
private def heathPagesFor (tree : System.FilePath) (_n _maxProp : Nat) (_ownTexts : Array String) :
    IO (Array (Nat × Nat)) := do
  let mut set : Std.HashSet (Nat × Nat) := {}
  for p in [1 : V1.heathVol1Pages + 1] do
    set := set.insert (1, p)
  let mut files : Array System.FilePath := #[]
  for d in V1.bookITextDirs do
    if ← isPathDir (tree / d) then
      for f in ← (tree / d).walkDir do
        if ← isRegularFile f then files := files.push f
  for f in V1.bookITextFiles do
    if ← isRegularFile (tree / f) then files := files.push (tree / f)
  for f in files do
    for vp in citedPagesIn (utf8Lossy (← IO.FS.readBinFile f)) do
      set := set.insert vp
  return set.toArray.qsort (fun a b => a.1 < b.1 || (a.1 == b.1 && a.2 < b.2))


private def loadGraph (inp : CoreIn) : IO (Except Finding Verify.Graph) := do
  let s ← match ← readDeclaredAt inp "units/units.json" with
    | .ok s => pure s | .error f => return .error f
  match Verify.JValue.parse s >>= Verify.Graph.parse with
  | .ok g => return .ok g | .error e => return .error (inputMalformed "units/units.json" e)

private def sourceDigest (inp : CoreIn) (row : Source) : IO (Except Finding (Option String)) := do
  let leafRel := s!"vol{row.vol}/{row.leaf}.png"
  if let some d := inp.heath.dir? then
    let p := d / leafRel
    if ← p.pathExists then
      if !(← isRegularFile p) then return .error (inputUnreadable ("--heath/" ++ leafRel) "not a regular leaf image")
      try
        let b ← IO.FS.readBinFile p
        if b.isEmpty then return .error (inputEmpty ("--heath/" ++ leafRel) "empty leaf image")
        return .ok (some (Base.Sha256.digest b))
      catch _ => return .error (inputUnreadable ("--heath/" ++ leafRel) "cannot read leaf image")
  -- review-b1 A41-01: a leaf digest is attested only from outside the judged tree: the `--heath` store, or the evidence
  -- packet's `reads/heath-1908.lock` (INTERFACE part 9). A lock shipped inside the tree attests nothing.
  let locks := (inp.heath.dir?.map (fun d => (d / "heath-1908.lock", "--heath/heath-1908.lock"))).toArray ++
    (inp.evidence?.map (fun d => (d / "reads/heath-1908.lock", "evidence/reads/heath-1908.lock"))).toArray
  for (p, anchor) in locks do
    if !(← p.pathExists) then continue
    let txt ← match ← readUtf8File p with
      | .ok s => pure s | .error e => return .error (inputUnreadable anchor e)
    if (trimStr txt).isEmpty then return .error (inputEmpty anchor "empty leaf lock")
    let mut seen : Std.HashSet String := {}
    let mut found := none
    let mut count := 0
    for raw in txt.splitOn "\n" do
      let l := trimStr raw
      if l.isEmpty || l.startsWith "#" then continue
      match l.splitOn "  " with
      | [sha, key] =>
        if !digest sha || key.isEmpty || seen.contains key then return .error (inputMalformed anchor "bad or duplicate lock entry")
        seen := seen.insert key
        count := count + 1
        -- Printed-page OCR keys (heath:v1-p241) do not attest image bytes.
        if key == leafRel || key == s!"heath:v{row.vol}-{row.leaf}" then found := some sha
      | _ => return .error (inputMalformed anchor "expected '<sha256>  <leaf key>'")
    if count == 0 then return .error (inputEmpty anchor "zero leaf lock entries")
    if found.isSome then return .ok found
    return .error (inputMissing (anchor ++ "/" ++ leafRel) "lock has no digest for the declared leaf")
  if inp.heath.dir?.isSome then return .error (inputMissing ("--heath/" ++ leafRel) "missing declared leaf image and lock")
  return .ok none

private def headerLeaf? (s : String) : Option String := do
  let first := firstLine s
  let (_, m) ← Base.Regex.search (Base.Regex.const "figure on (n[0-9]+)") (Base.str first)
  (m.caps[0]?.join).map Base.text

-- Validate the container syntax so rehashing a truncated SVG cannot make it green.
private def svgComplete (s : String) : Bool := Id.run do
  let cs := s.toList.toArray
  let starts := fun i t => (findSubFrom cs t.toList.toArray i) == some i
  let mut stack : Array String := #[]
  let mut root := false
  let mut i := 0
  while i < cs.size do
    if cs[i]! != '<' then
      if stack.isEmpty && !cs[i]!.isWhitespace && cs[i]! != '\uFEFF' then return false
      i := i + 1
      continue
    let ending := if starts i "<!--" then some ("-->", 4)
      else if starts i "<?" then some ("?>", 2)
      else if starts i "<![CDATA[" && !stack.isEmpty then some ("]]>", 9) else none
    if let some (stop, n) := ending then
      let some j := findSubFrom cs stop.toList.toArray (i + n) | return false
      i := j + stop.length
      continue
    let closing := cs[i + 1]? == some '/'
    let start := i + (if closing then 2 else 1)
    let mut j := start
    while j < cs.size && (cs[j]!.isAlphanum || cs[j]! == '_' || cs[j]! == '-' || cs[j]! == ':' || cs[j]! == '.') do j := j + 1
    if j == start then return false
    let name := String.ofList (cs.extract start j).toList
    let attrStart := j
    let mut quote : Option Char := none
    while j < cs.size do
      let c := cs[j]!
      if let some q := quote then
        if c == q then quote := none
      else if c == '"' || c == '\'' then quote := some c
      else if c == '>' then break
      else if c == '<' then return false
      j := j + 1
    if j == cs.size || quote.isSome then return false
    let tail := trimStr (String.ofList (cs.extract attrStart j).toList)
    if closing then
      if !tail.isEmpty || stack.back? != some name then return false
      stack := stack.pop
    else
      if stack.isEmpty then
        if root || name != "svg" then return false
        root := true
      if !tail.endsWith "/" then stack := stack.push name
    i := j + 1
  return root && stack.isEmpty

/-- Figure provenance only. Crop coordinates bind the whole source leaf, as the spec permits. -/
private def runSource (inp : CoreIn) (u : BookIUnit) : IO CoreOut := do
  let rows ← match ← loadSources inp with
    | .ok r => pure r | .error f => return .ofFindings #[f]
  let graph ← match ← loadGraph inp with
    | .ok g => pure g | .error f => return .ofFindings #[f]
  let some gu := graph.units.find? (·.short == u.short) | return .ofFindings #[inputMalformed "units/units.json" "unit has no charter"]
  let own := fun rel => gu.claims rel
  let disk := (← walkRegularFiles (inp.tree / "figures/I")).filter (·.endsWith ".svg") |>.map ("figures/I/" ++ ·)
  let relevant := rows.filter (fun r => r.unitName == u.short || own r.figure)
  let mut fs := #[]
  for row in rows do
    if !inp.units.any (·.short == row.unitName) then
      fs := fs.push { key := mkKey "unit_mismatch" [pathAnchor row.figure], msg := row.figure ++ ": " ++ "source manifest names a nonexistent proposition unit" }
  for rel in disk.filter own do
    if !rows.any (·.figure == rel) then fs := fs.push { key := mkKey "undeclared" [pathAnchor rel], msg := rel ++ ": " ++ "owned figure has no source row" }
  let euclid := relevant.filter (fun r => r.unitName == u.short && r.kind == "euclid")
  if euclid.isEmpty then fs := fs.push { key := "euclid_figure_absent", msg := s!"{u.short} has no Euclid source row" }
  if euclid.size > 1 then fs := fs.push { key := "euclid_figure_count", msg := s!"{u.short} has {euclid.size} Euclid rows" }
  let headerRel := s!"heath/I/{pad2 u.num}.md"
  let header ← match ← readDeclaredAt inp headerRel with
    | .ok s => pure s | .error f => return .ofFindings (fs.push f)
  if (trimStr header).isEmpty then return .ofFindings (fs.push (inputEmpty headerRel "empty Heath text"))
  let mut ownTexts := #[]
  for rel in (← walkRegularFiles inp.tree [".git", ".lake", ".v1-work", ".v1-inputs", "v1"]).filter (fun r => own r && !r.endsWith ".svg") do
    match ← readDeclaredAt inp rel with
    | .error f => fs := fs.push f
    | .ok s => ownTexts := ownTexts.push s
  let maxProp := (inp.units.map (·.num)).foldl max 0
  if (← sourcePages? inp.tree u.num).isNone then fs := fs.push (inputMalformed headerRel "Heath source header has no printed page range")
  if u.num < maxProp then
    let nextRel := s!"heath/I/{pad2 (u.num + 1)}.md"
    match ← readDeclaredAt inp nextRel with
    | .error f => fs := fs.push f
    | .ok _ => if (← sourcePages? inp.tree (u.num + 1)).isNone then fs := fs.push (inputMalformed nextRel "malformed next-unit source header")
  let pages ← heathPagesFor inp.tree u.num maxProp ownTexts
  let sourceHeader := Base.Regex.search sourcePagesRx (Base.str (firstLine header))
  for row in relevant do
    if (rows.filter (·.figure == row.figure)).size > 1 then fs := fs.push { key := mkKey "duplicate_row" [pathAnchor row.figure], msg := row.figure ++ ": " ++ "duplicate figure source row" }
    let owners := graph.units.filter (·.claims row.figure)
    if row.unitName != u.short || owners.size != 1 || !own row.figure then fs := fs.push { key := mkKey "unit_mismatch" [pathAnchor row.figure], msg := row.figure ++ ": " ++ "source unit differs from the unique charter owner" }
    let canonical := s!"figures/I/{pad2 u.num}.svg"
    if (row.kind == "euclid") != (row.figure == canonical) then fs := fs.push (inputMalformed sourcesRel s!"{row.figure}: Euclid/own kind does not match the canonical figure")
    let svg ← match ← readDeclaredAt inp row.figure with
      | .ok s => pure s
      | .error f => fs := fs.push f; fs := fs.push { key := mkKey "file_absent" [pathAnchor row.figure], msg := row.figure ++ ": " ++ "declared SVG cannot be read" }; continue
    if (trimStr svg).isEmpty then fs := fs.push (inputEmpty (pathAnchor row.figure) (row.figure ++ ": empty SVG"))
    else if !svgComplete svg then fs := fs.push (inputMalformed (pathAnchor row.figure) (row.figure ++ ": malformed or truncated SVG container"))
    if Base.Sha256.digest svg.toUTF8 != row.svgSha then fs := fs.push { key := mkKey "svg_digest_mismatch" [pathAnchor row.figure], msg := row.figure ++ ": " ++ "SVG bytes differ from the manifest digest" }
    if row.kind == "own" then continue
    if !digest row.sourceSha then fs := fs.push { key := mkKey "source_digest_absent" [pathAnchor row.figure], msg := row.figure ++ ": " ++ "missing or invalid leaf digest" }
    if !pages.contains (row.vol, row.page) then fs := fs.push { key := mkKey "source_not_in_read_set" [pathAnchor row.figure], msg := row.figure ++ ": " ++ s!"heath:v{row.vol}-p{pad3 row.page} is outside this unit's read set" }
    let headerAgrees := sourceHeader.any fun (_, m) =>
      let number := fun i => (m.caps[i]?.join).bind (fun x => (Base.text x).toNat?)
      number 0 == some row.vol &&
        (match number 1, number 3, (row.leaf.drop 1).toString.toNat? with
        | some pageStart, some leafStart, some leaf => row.page + leafStart == leaf + pageStart
        | _, _, _ => false)
    if headerLeaf? header != some row.leaf || !headerAgrees then fs := fs.push { key := mkKey "leaf_mismatch" [pathAnchor row.figure], msg := row.figure ++ ": " ++ "source volume, printed page or figure leaf contradicts the Heath header" }
    match ← sourceDigest inp row with
    | .error f => fs := fs.push f
    | .ok none =>
      fs := fs.push (inputMissing "--heath" "no scan or leaf digest lock supplied")
      fs := fs.push { key := mkKey "source_unchecked" [pathAnchor row.figure], msg := row.figure ++ ": " ++ "source image digest cannot be checked" }
    | .ok (some sha) => if digest row.sourceSha && sha != row.sourceSha then fs := fs.push { key := mkKey "source_digest_mismatch" [pathAnchor row.figure], msg := row.figure ++ ": " ++ "source image differs from its pinned digest" }
  return .ofFindings fs

private def imageSources (s : String) : Array String := Id.run do
  let s := String.intercalate "\n" (Links.maskedLines s).toList
  let cs := s.toList.toArray
  let mut out := #[]
  let mut i := 0
  while i < cs.size do
    -- Inline code is text, while backticks within a quoted HTML attribute are literal.
    if cs[i]! == '`' then
      let mut n := 1
      while cs[i + n]? == some '`' do n := n + 1
      if let some stop := findSubFrom cs (Array.replicate n '`') (i + n) then i := stop + n
      else i := i + n
      continue
    if cs[i]! == '!' && cs[i + 1]? == some '[' then
      if let some stop := Links.bracketEnd cs (i + 1) true true then
        if cs[stop + 1]? == some '(' then
          if let some src := Links.destination cs (stop + 2) then out := out.push src
        i := stop + 1
        continue
    if cs[i]! != '<' then i := i + 1; continue
    if !(Links.asciiAlpha (cs[i + 1]?.getD ' ')) then i := i + 1; continue
    let mut nameEnd := i + 1
    while nameEnd < cs.size && (cs[nameEnd]!.isAlphanum || cs[nameEnd]! == ':' || cs[nameEnd]! == '-') do nameEnd := nameEnd + 1
    if !(cs[nameEnd]?.any (fun c => c.isWhitespace || c == '/' || c == '>')) then i := i + 1; continue
    let tagName := (String.ofList (cs.extract (i + 1) nameEnd).toList).toLower
    let mut tagEnd := nameEnd
    let mut quote : Option Char := none
    while tagEnd < cs.size do
      let c := cs[tagEnd]!
      if let some q := quote then
        if c == q then quote := none
      else if c == '"' || c == '\'' then quote := some c
      else if c == '>' then break
      tagEnd := tagEnd + 1
    if tagEnd == cs.size then i := i + 1; continue
    if tagName == "img" then
      let mut j := nameEnd
      while j < tagEnd do
        while j < tagEnd && (cs[j]!.isWhitespace || cs[j]! == '/') do j := j + 1
        let start := j
        while j < tagEnd && !(cs[j]!.isWhitespace || #[ '=', '/', '<', '>', '"', '\'', '`'].contains cs[j]!) do j := j + 1
        if j == start then j := j + 1; continue
        let attr := (String.ofList (cs.extract start j).toList).toLower
        while j < tagEnd && cs[j]!.isWhitespace do j := j + 1
        if cs[j]? != some '=' then continue
        j := j + 1
        while j < tagEnd && cs[j]!.isWhitespace do j := j + 1
        let quoted := cs[j]? == some '"' || cs[j]? == some '\''
        let q := cs[j]?.getD ' '
        if quoted then j := j + 1
        let valueStart := j
        while j < tagEnd && (if quoted then cs[j]! != q else !(cs[j]!.isWhitespace || #['<', '>', '"', '\'', '=', '`'].contains cs[j]!)) do j := j + 1
        let value := String.ofList (cs.extract valueStart j).toList
        if attr == "src" then out := out.push ((Links.htmlUnescape value).toOption.getD value)
        if quoted && cs[j]? == some q then j := j + 1
    i := tagEnd + 1
  return out
private def asset (src : String) : String :=
  let raw := ((src.splitOn "#").headD src).splitOn "?" |>.headD src
  (canonTreeRelPath ("book/I/" ++ raw)).toOption.getD ("invalid/" ++ raw)

private def runPage (inp : CoreIn) (u : BookIUnit) : IO CoreOut := do
  let rows ← match ← loadSources inp with
    | .ok r => pure r | .error f => return .ofFindings #[f]
  let page := s!"book/I/{pad2 u.num}.md"
  let text ← match ← readDeclaredAt inp page with
    | .ok s => pure s | .error f => return .ofFindings #[f]
  if (trimStr text).isEmpty then return .ofFindings #[inputEmpty page "empty page"]
  let mut proofText := ""
  let mut inProof := false
  let mut headingCount := 0
  for ln in Links.maskedLines text do
    if (trimStr ln).startsWith "## " then
      inProof := trimStr ln == "## Euclid's proof"
      if inProof then headingCount := headingCount + 1
    else if inProof then proofText := proofText ++ ln ++ "\n"
  let proofAssets := (imageSources proofText).map asset
  let expected := rows.filter (fun r => r.unitName == u.short && r.kind == "euclid") |>.map (·.figure)
  let mut fs := #[]
  if headingCount != 1 || proofAssets != expected || expected.size != 1 then fs := fs.push { key := mkKey "asset_mismatch" [pathAnchor page], msg := page ++ ": " ++ "Euclid proof must show exactly this unit's declared Euclid figure" }
  for src in (imageSources text).map asset do
    if !rows.any (·.figure == src) then fs := fs.push { key := mkKey "asset_undeclared" [pathAnchor src], msg := src ++ ": " ++ "page image has no source declaration" }
  return .ofFindings fs

def sourceCore (inp : CoreIn) (u : BookIUnit) : IO CoreOut := Shared.withTreeInputs inp do
  try return safeKeys (← runSource inp u)
  catch e => return .ofFindings #[inputUnreadable "figures/I" s!"cannot read figure inputs: {e}"]
def pageCore (inp : CoreIn) (u : BookIUnit) : IO CoreOut := Shared.withTreeInputs inp do
  try return safeKeys (← runPage inp u)
  catch e => return .ofFindings #[inputUnreadable s!"book/I/{pad2 u.num}.md" s!"cannot read page inputs: {e}"]

def control : Control := {
  id := "A-41", family := "edition", scope := "unit", control := "Published figures are bound to Heath sources and units"
  redWhen := "figure provenance, digest, read-set membership or page asset differs", upstream := "source manifest, SVG, Heath headers, scan leaf and page", release := "all"
  note := "R603 item 4: provenance only; drawings judged by readers, geometry deferred to v2"
  edges := #[
    { id := "figures_source", check := "figures_source", fromPats := #["heath:u", "text:u", "evidence"], toPat := "figures:u", status := .built, order := 360 },
    { id := "page_figures", check := "page_figures", fromPats := #["figures:u"], toPat := "page:u", status := .built, order := 370 }]
  routes := #[
    { check := "figures_source", clean := "testdata/chain/A-41/clean", plant := "testdata/chain/A-41/plant-nodigest", target := "figures:I.1", key := "source_digest_absent:figures/I/01.svg" },
    { check := "page_figures", clean := "testdata/chain/A-41/clean", plant := "testdata/chain/A-41/plant-asset", target := "page:I.1", key := "asset_mismatch:book/I/01.md" }]
  plants := #[
    { check := "page_figures", fixture := "testdata/chain/A-41/plant-less-than-asset", target := "page:I.1", key := "asset_undeclared:figures/I/99.svg" },
    { check := "page_figures", fixture := "testdata/chain/A-41/plant-unquoted-asset", target := "page:I.1", key := "asset_undeclared:figures/I/99.svg" },
    { check := "figures_source", fixture := "testdata/chain/A-41/plant-colon-path", target := "figures:I.1", key := "svg_digest_mismatch:h7a029c32c985" },
    { check := "figures_source", fixture := "testdata/chain/A-41/plant-svg-truncated", target := "figures:I.1", key := "input_malformed:figures/I/01.svg" },
    { check := "figures_source", fixture := "testdata/chain/A-41/plant-no-scan", target := "figures:I.1", key := "input_missing:--heath" },
    { check := "figures_source", fixture := "testdata/chain/A-41/plant-source-unreadable", target := "figures:I.1", key := "input_unreadable:--heath/vol1/n261.png" },
    { check := "figures_source", fixture := "testdata/chain/A-41/plant-header-unreadable", target := "figures:I.1", key := "input_unreadable:heath/I/01.md" },
    { check := "figures_source", fixture := "testdata/chain/A-41/plant-svg-unreadable", target := "figures:I.1", key := "input_unreadable:figures/I/01.svg" },
    { check := "page_figures", fixture := "testdata/chain/A-41/plant-page-unreadable", target := "page:I.1", key := "input_unreadable:book/I/01.md" },
    { check := "figures_source", fixture := "testdata/chain/A-41/plant-lock-empty", target := "figures:I.1", key := "input_empty:--heath/heath-1908.lock" },
    { check := "figures_source", fixture := "testdata/chain/A-41/plant-lock-malformed", target := "figures:I.1", key := "input_malformed:--heath/heath-1908.lock" },
    { check := "figures_source", fixture := "testdata/chain/A-41/plant-digest-mismatch", target := "figures:I.1", key := "source_digest_mismatch:figures/I/01.svg" },
    { check := "figures_source", fixture := "testdata/chain/A-41/plant-undeclared", target := "figures:I.1", key := "undeclared:figures/I/01-idea.svg" },
    { check := "figures_source", fixture := "testdata/chain/A-41/plant-duplicate", target := "figures:I.1", key := "duplicate_row:figures/I/01.svg" },
    { check := "figures_source", fixture := "testdata/chain/A-41/plant-leaf", target := "figures:I.1", key := "leaf_mismatch:figures/I/01.svg" },
    { check := "figures_source", fixture := "testdata/chain/A-41/plant-readset", target := "figures:I.1", key := "source_not_in_read_set:figures/I/01.svg" },
    { check := "figures_source", fixture := "testdata/chain/A-41/plant-manifest-missing", target := "figures:I.1", key := "input_missing:figures/I/SOURCES.tsv" },
    { check := "figures_source", fixture := "testdata/chain/A-41/plant-svg-missing", target := "figures:I.1", key := "input_missing:figures/I/01.svg" },
    { check := "figures_source", fixture := "testdata/chain/A-41/plant-header-missing", target := "figures:I.1", key := "input_missing:heath/I/01.md" },
    { check := "figures_source", fixture := "testdata/chain/A-41/plant-source-missing", target := "figures:I.1", key := "input_missing:--heath/vol1/n261.png" },
    { check := "page_figures", fixture := "testdata/chain/A-41/plant-page-missing", target := "page:I.1", key := "input_missing:book/I/01.md" },
    { check := "figures_source", fixture := "testdata/chain/A-41/plant-unreadable", target := "figures:I.1", key := "input_unreadable:figures/I/SOURCES.tsv" },
    { check := "figures_source", fixture := "testdata/chain/A-41/plant-malformed", target := "figures:I.1", key := "input_malformed:figures/I/SOURCES.tsv" },
    { check := "figures_source", fixture := "testdata/chain/A-41/plant-empty", target := "figures:I.1", key := "input_empty:figures/I/SOURCES.tsv" },
    { check := "figures_source", fixture := "testdata/chain/A-41/plant-tree-lock", target := "figures:I.1", key := "input_missing:--heath/vol1/n261.png" }]
  inputs := #["figures/I/SOURCES.tsv", "figures/I/*.svg", "units/units.json", "heath/I/NN.md", "unit owned texts", "next unit Heath header", "--heath", "--heath:heath-1908.lock", "--evidence:reads/heath-1908.lock", "book/I/NN.md"]
  causes := #["duplicate_row", "undeclared", "file_absent", "unit_mismatch", "euclid_figure_absent", "euclid_figure_count", "source_digest_absent", "source_digest_mismatch", "source_unchecked", "source_not_in_read_set", "leaf_mismatch", "svg_digest_mismatch", "asset_mismatch", "asset_undeclared"]
  cores := #[("figures_source", .unit sourceCore), ("page_figures", .unit pageCore)]
}
end V1.Controls.A41

/-! ## Adapter -/
