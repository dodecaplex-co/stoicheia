import V1.Controls.Core
import V1.Controls.Adapt
import V1.Controls.Shared.TreeInputs

/-!
E21 / R603 item 3: exact Heath transcription, with reviewed, byte-bound exceptions.

The complete normalization is `Heath.tokens` in `V1.Controls.Core` part 7, shared
with E15. It preserves words, punctuation, digits,
brackets and ordinary letter case. No edit distance or similarity can grant a pass.
Sentence identities are content SHA-256 prefixes, never physical line/array positions.
The reviewed table and page lock live in --heath, so the existing heath:u digest owns
every external dependency even in the pre-E1 engine (see NOTES.md).
-/

namespace V1.Controls.E21
open V1 V1.Chain V1.Controls
open V1.Controls.Heath

/-! ## Core -/

def exceptionHeader : String :=
  "unit\tsentence\tocr_text\tedition_text\tverdict\tpage\tpage_digest\tsentence_digest\tchecked_by\treviewed_by"

def manifestHeader : String := "page\tscan\thow\tsha256"

/-- The reviewed table's row identity: `t` and 16 hex of the SHA-256 of the hashed text. Kept as built (GF-05) because
    the owner-approved table (R613.1, 456 rows) is keyed by it; it is a table column, never a finding key. -/
def sentenceId (text : String) : String :=
  "t" ++ String.ofList ((Base.Sha256.digest text.toUTF8).toList.take 16)

/-- The finding-key anchor of a sentence (FROZEN-FIRST part 5; ADAPT E21 item 3): `hashAnchor` of the same hashed
    text as `sentenceId`, so `h` and the first 12 of the same 16 hex digits. -/
def sentenceAnchor (text : String) : String := hashAnchor text

/-- The key anchor of a table row's identity (`t` + 16 hex, made by `sentenceId` from a text): `h` and its first 12
    hex digits, which is `sentenceAnchor` of that same text. Used only for a row whose sentence is gone. -/
def rowAnchor (sentence : String) : String :=
  "h" ++ String.ofList ((sentence.toList.drop 1).take 12)

structure Sentence where
  id : String
  /-- `sentenceAnchor` of the text `id` was made from: the anchor in this sentence's finding keys. -/
  anchor : String
  text : String
  lineNo : Nat
  deriving Inhabited, Repr

structure Transcription where
  pages : Array Nat
  sentences : Array Sentence
  deriving Inhabited

/-- Repeated words in the two cases of a proof need distinct identities. Use the
smallest distinguishing context of neighboring paragraph content hashes, with explicit
bookend markers. No line number or occurrence index enters the identity. -/
private def stabilizeIds (ss : Array Sentence) : Array Sentence := Id.run do
  let hashes := ss.map (fun s => Base.Sha256.digest s.text.toUTF8)
  let context := fun (i radius : Nat) =>
    let before := hashes.extract (i - radius) i
    let after := hashes.extract (i + 1) (min ss.size (i + radius + 1))
    (if i < radius then "BOF|" else "before|") ++
      String.intercalate ":" before.toList ++
      "|target|" ++ hashes[i]! ++ "|after|" ++
      String.intercalate ":" after.toList ++
      (if i + radius + 1 >= ss.size then "|EOF" else "|more")
  let mut out := ss
  let mut pending := (Array.range ss.size).filter fun i =>
    (Array.range ss.size).any (fun j => j != i && ss[j]!.text == ss[i]!.text)
  for radius in [1:ss.size + 1] do
    if pending.isEmpty then break
    let contexts := pending.map (fun i => (i, context i radius))
    let mut counts : Std.HashMap String Nat := {}
    for (_, c) in contexts do counts := counts.insert c (counts.getD c 0 + 1)
    let mut remaining := #[]
    for (i, c) in contexts do
      if counts.getD c 0 == 1 then out := out.set! i { ss[i]! with id := sentenceId c, anchor := sentenceAnchor c }
      else remaining := remaining.push i
    pending := remaining
  return out

private def pageRange (s : String) : Except String (Array Nat) := do
  let ps := (s.replace "–" "-").splitOn "-"
  let (a, b) ← match ps with
    | [a] => do
      let some n := (trimStr a).toNat? | throw "invalid source page"
      pure (n, n)
    | [a, b] => do
      let some n := (trimStr a).toNat? | throw "invalid first source page"
      let some m := (trimStr b).toNat? | throw "invalid last source page"
      pure (n, m)
    | _ => throw "expected one page or one inclusive page range"
  if a == 0 || b < a || b > 429 || b - a > 9 then throw "source pages out of bounds"
  return (Array.range (b - a + 1)).map (· + a)

/-- Parse every prose paragraph, including heading, enunciation, closing formulae and
porisms. A wrapped paragraph remains one content-identified sentence/reading unit.
Excluded are the enunciation's outer Markdown asterisks and every complete one-line
metadata comment that stands between paragraphs: the one Source line, before the
heading, and any other such line wherever it stands, after the heading too. A comment
inside a paragraph, or one not closed on its line, is refused. An excluded comment
hides no text: every remaining sentence must still match the OCR in order, so moving a
sentence into a comment is red (the next sentence no longer follows, or the parse fails). -/
def parseTranscription (num : Nat) (raw : String) : Except String Transcription := do
  if (trimStr raw).isEmpty then throw "empty transcription"
  let mut pages : Array Nat := #[]
  let mut heading := false
  let mut enunciation := false
  let mut sentences : Array Sentence := #[]
  let mut para := ""
  let mut paraLine := 0
  let mut lineNo := 0
  let srcPrefix := "<!-- Source: T. L. Heath, The Thirteen Books of Euclid's Elements, vol. 1 (Cambridge, 1908), "
  for line in (raw.replace "\r\n" "\n").splitOn "\n" ++ [""] do
    lineNo := lineNo + 1
    let ln := trimStr line
    if ln.startsWith "<!--" then
      if !para.isEmpty || !ln.endsWith "-->" then throw "inline or unclosed metadata comment"
      if ln.startsWith "<!-- Source:" then
        if heading || !pages.isEmpty || !ln.startsWith srcPrefix then throw "duplicate or malformed Source line"
        let tail := String.ofList (ln.toList.drop srcPrefix.length)
        let pstr ← if tail.startsWith "pp. " then pure (String.ofList (tail.toList.drop 4))
          else if tail.startsWith "p. " then pure (String.ofList (tail.toList.drop 3))
          else throw "Source line has no pages"
        if !(pstr.contains ';') then throw "truncated Source line"
        pages ← pageRange ((pstr.splitOn ";").headD "")
      continue
    if ln.startsWith "#" then
      if heading || pages.isEmpty then throw "missing Source line or repeated heading"
      if ln != s!"# Proposition {num}" && ln != s!"# [Proposition {num}" then
        throw "wrong proposition heading"
      heading := true
      let t := String.ofList (ln.toList.drop 2) ++ "."
      sentences := sentences.push { id := sentenceId t, anchor := sentenceAnchor t, text := t, lineNo }
      continue
    if ln.isEmpty then
      if !para.isEmpty then
        if !enunciation then
          let chunks := para.splitOn "*"
          let ["", body, after] := chunks | throw "missing or malformed italic enunciation"
          let suffix := trimStr after
          if body.isEmpty || (!suffix.isEmpty && !(suffix.startsWith "[" && suffix.endsWith "]")) then
            throw "missing italic enunciation"
          para := body ++ (if suffix.isEmpty then "" else " " ++ suffix)
          enunciation := true
        if para.contains '*' || para.contains '`' || containsSub para "<!--" || containsSub para "-->" then
          throw "unsupported markup in transcription (requires an explicit parser change)"
        if (tokens para).isEmpty || (tokens para).size > 512 then throw "empty or oversized sentence"
        sentences := sentences.push { id := sentenceId para, anchor := sentenceAnchor para, text := para, lineNo := paraLine }
        para := ""
    else
      if !heading then throw "text before Source/heading"
      if para.isEmpty then paraLine := lineNo else para := para ++ "\n"
      para := para ++ ln
  if pages.isEmpty || !enunciation || sentences.size < 3 then throw "missing Source, enunciation, or proof"
  if sentences.size > 128 then throw "more than 128 reading units in one proposition"
  let terminal := if num <= 3 then "(Being) what it was required to do."
    else if num == 4 then "(Being) what it was required to prove."
    else if num == 39 then "Therefore etc."
    else if num == 40 then "Q. E. D.]"
    else if (#[9, 10, 11, 12, 22, 23, 31, 42, 44, 45, 46] : Array Nat).contains num then "Q. E. F."
    else "Q. E. D."
  if num == 15 then
    if sentences.size < 4 || tokens sentences[sentences.size - 2]!.text != tokens terminal ||
        (tokens sentences.back!.text).extract 0 3 != tokens "[PORISM." ||
        (tokens sentences.back!.text).back? != some "]" then
      throw "truncated proof/porism"
  else if tokens sentences.back!.text != tokens terminal then throw "truncated proof or altered terminal formula"
  return { pages, sentences := stabilizeIds sentences }

/-- Bounded, regular-file-only input. Nonregular paths (including symlinks/FIFOs) are
unreadable inputs and are never opened. No subprocesses, network or clock. -/
def readInput (p : System.FilePath) (anchor : String) (limit : Nat := 2097152) : IO (Except Finding String) := do
  try
    let md ← p.symlinkMetadata
    if md.type != .file then return .error (inputUnreadable anchor s!"{anchor}: not a regular file")
    if md.byteSize.toNat > limit then return .error (inputMalformed anchor s!"{anchor}: exceeds {limit} bytes")
    let bytes ← IO.FS.withFile p .read fun h => h.read (limit + 1).toUSize
    if bytes.size > limit then return .error (inputMalformed anchor s!"{anchor}: oversized input")
    if bytes.size != md.byteSize.toNat then return .error (inputUnreadable anchor s!"{anchor}: short or changed read")
    let some txt := String.fromUTF8? bytes
      | return .error (inputUnreadable anchor s!"{anchor}: invalid UTF-8")
    if txt.contains '\u0000' then return .error (inputMalformed anchor s!"{anchor}: NUL in text")
    if (trimStr txt).isEmpty then return .error (inputEmpty anchor s!"{anchor}: empty input")
    return .ok txt
  catch e =>
    match e with
    | .noFileOrDirectory .. => return .error (inputMissing anchor s!"missing {anchor}")
    | _ => return .error (inputUnreadable anchor s!"cannot read {anchor}")

private def tableLines (txt : String) : Array String :=
  let ls := (txt.splitOn "\n").toArray
  if ls.back? == some "" then ls.pop else ls

def parseManifest (txt : String) : Except String (Std.HashMap Nat String) := do
  let ls := tableLines txt
  if ls.size < 2 || ls[0]! != manifestHeader then throw "missing header or empty page lock"
  let mut out : Std.HashMap Nat String := {}
  for line in ls.extract 1 ls.size do
    let [p, scan, how, digest] := line.splitOn "\t" | throw "malformed page-lock row"
    let some page := p.toNat? | throw "non-numeric page-lock page"
    if page == 0 || page > 429 || out.contains page || scan.toNat?.isNone || how.isEmpty || !isHexLower64 digest then
      throw "invalid/duplicate page-lock row"
    out := out.insert page digest
  return out

def escapeCell (s : String) : String := s.replace "\\" "\\\\" |>.replace "\t" "\\t" |>.replace "\n" "\\n" |>.replace "\r" "\\r"

private def unescapeCell (s : String) : Except String String := do
  let mut out := ""
  let mut esc := false
  for c in s.toList do
    if esc then
      out := out.push (← match c with
        | 'n' => pure '\n' | 'r' => pure '\r' | 't' => pure '\t' | '\\' => pure '\\'
        | _ => throw "unknown TSV escape")
      esc := false
    else if c == '\\' then esc := true
    else out := out.push c
  if esc then throw "truncated TSV escape"
  return out

def pageRel (n : Nat) : String := s!"vol1/p{pad3 n}.txt"

structure ExceptionRow where
  unit : String
  sentence : String
  ocrText : String
  editionText : String
  verdict : String
  pages : Array Nat
  pageDigests : Array String
  sentenceDigest : String
  deriving Inhabited, Repr

def parseExceptions (txt : String) : Except String (Array ExceptionRow) := do
  let ls := tableLines txt
  if ls.isEmpty || ls[0]! != exceptionHeader then throw "missing exceptions header"
  let mut rows : Array ExceptionRow := #[]
  let mut seen : Std.HashSet String := {}
  for line in ls.extract 1 ls.size do
    let [unit, sent, ocr, edition, verdict, page, digests, sd, checked, reviewed] := line.splitOn "\t"
      | throw "exception row must have ten columns"
    let ocr ← unescapeCell ocr
    let edition ← unescapeCell edition
    let verdict ← unescapeCell verdict
    let some n := (String.ofList (unit.toList.drop 2)).toNat? | throw "invalid exception unit"
    if unit != s!"I.{n}" || n < 1 || n > 48 then throw "invalid exception unit"
    if sent.length != 17 || !sent.startsWith "t" ||
        !(sent.toList.drop 1 |>.all (fun c => "0123456789abcdef".contains c)) ||
        sd != Base.Sha256.digest edition.toUTF8 then throw "unbound exception sentence"
    if tokens ocr == tokens edition then throw "exact exception"
    if !((verdict.startsWith "OCR error: " && (verdict.toList.drop 11).any (fun c => !isSpace c)) ||
        (verdict.startsWith "edition choice: " && (verdict.toList.drop 16).any (fun c => !isSpace c))) ||
        checked != "Opus" || reviewed != "Astra" then
      throw "exception needs a reason, Opus page check and Astra review"
    let mut pages : Array Nat := #[]
    for rel in page.splitOn "+" do
      let some p := (String.ofList (rel.toList.drop 6 |>.take 3)).toNat? | throw "invalid exception page"
      if rel != pageRel p || p == 0 || p > 429 || pages.contains p || pages.back?.any (· >= p) then
        throw "invalid, duplicate or unordered exception page"
      pages := pages.push p
    let ds := (digests.splitOn "+").toArray
    if ds.size != pages.size || !(ds.all isHexLower64) then throw "invalid exception page digests"
    let identity := unit ++ ":" ++ sent
    if seen.contains identity then throw "duplicate exception identity"
    seen := seen.insert identity
    rows := rows.push {
      unit, sentence := sent, ocrText := ocr, editionText := edition,
      verdict, pages, pageDigests := ds, sentenceDigest := sd }
  return rows

structure Page where
  num : Nat
  text : String
  digest : String
  deriving Inhabited

structure Difference where
  sentence : Sentence
  cursor : Nat
  exception? : Option ExceptionRow := none
  contiguous : Bool := false
  deriving Inhabited

structure Audit where
  out : CoreOut := {}
  pages : Array Page := #[]
  words : Array String := #[]
  wordPages : Array Nat := #[]
  differences : Array Difference := #[]
  checked : Nat := 0

private def findWords (hay needle : Array String) (cursor : Nat) : Option Nat := Id.run do
  if needle.isEmpty || needle.size > hay.size then return none
  for i in [cursor:hay.size - needle.size + 1] do
    if hay[i]! != needle[0]! then continue
    let mut equal := true
    for j in [:needle.size] do
      if hay[i+j]! != needle[j]! then equal := false; break
    if equal then return some i
  return none

def spanPages (wordPages : Array Nat) (start stop : Nat) : Array Nat := Id.run do
  let mut out : Array Nat := #[]
  for p in wordPages.extract start stop do
    if out.back? != some p then out := out.push p
  return out

/-- All exact and excepted matches consume their OCR tokens in order. A row is usable
only for the current sentence and the exact pages/digests of the consumed OCR span.
Rows for removed/changed/already-exact sentences are findings, never ignored. -/
def audit (inp : CoreIn) (u : BookIUnit) : IO Audit := do
  let rel := s!"heath/I/{pad2 u.num}.md"
  let fail := fun f => ({ out := CoreOut.ofFindings #[f] } : Audit)
  let raw ← match ← readInput (inp.tree / rel) rel 262144 with
    | .error f => return fail f
    | .ok txt => pure txt
  let tr ← match parseTranscription u.num raw with
    | .error e => return fail (inputMalformed rel e)
    | .ok tr => pure tr
  let some dir := inp.heath.dir?
    | return fail (inputMissing "--heath" "no OCR text store: pass --heath DIR")
  -- Anchors of outside inputs are `--heath/<rel>` (MERGE-RULES M7; ADAPT E21 item 5).
  let lockAnchor := "--heath/vol1/MANIFEST.tsv"
  let lockTxt ← match ← readInput (dir / "vol1/MANIFEST.tsv") lockAnchor 262144 with
    | .error f => return fail f
    | .ok txt => pure txt
  let lock ← match parseManifest lockTxt with
    | .error e => return fail (inputMalformed lockAnchor e)
    | .ok lock => pure lock
  let exAnchor := "--heath/EXCEPTIONS.tsv"
  let exTxt ← match ← readInput (dir / "EXCEPTIONS.tsv") exAnchor with
    | .error f => return fail f
    | .ok txt => pure txt
  let rows ← match parseExceptions exTxt with
    | .error e => return fail (inputMalformed exAnchor e)
    | .ok rows => pure (rows.filter (·.unit == u.short))
  let mut pages : Array Page := #[]
  let mut words : Array String := #[]
  let mut wordPages : Array Nat := #[]
  let mut fs : Array Finding := #[]
  for p in tr.pages do
    let anchor := "--heath/" ++ pageRel p
    match ← readInput (dir / pageRel p) anchor 262144 with
    | .error f => fs := fs.push f
    | .ok txt =>
      let digest := Base.Sha256.digest txt.toUTF8
      match lock[p]? with
      | none => fs := fs.push (inputMalformed lockAnchor s!"no lock row for {pageRel p}")
      | some expected =>
        if digest != expected then fs := fs.push (inputMalformed anchor s!"{anchor}: page digest differs from lock")
      let ws := tokens txt
      if ws.isEmpty || ws.size > 16384 then fs := fs.push (inputMalformed anchor "empty or oversized OCR token stream")
      words := words ++ ws
      wordPages := wordPages ++ Array.replicate ws.size p
      pages := pages.push { num := p, text := txt, digest }
  if !fs.isEmpty then return { out := CoreOut.ofFindings fs, pages }
  if words.size > 32768 then return fail (inputMalformed "--heath" "source token stream exceeds limit")
  for row in rows do
    let boundSentences := tr.sentences.filter (·.id == row.sentence)
    if boundSentences.size != 1 || boundSentences[0]!.text != row.editionText ||
        row.pages.any (fun p => !tr.pages.contains p) ||
        !(row.pages.zip row.pageDigests).all (fun (p, d) => pages.any (fun pg => pg.num == p && pg.digest == d)) then
      fs := fs.push { key := mkKey "stale_exception" [rel, rowAnchor row.sentence], msg := s!"{row.sentence}: exception no longer binds the sentence and source pages" }
  let mut differences : Array Difference := #[]
  let mut cursor := 0
  let mut started := false
  let mut pendingDifference := false
  for sentence in tr.sentences do
    let ws := tokens sentence.text
    let row? := rows.find? (·.sentence == sentence.id)
    let exact? := (findWords words ws cursor).filter (fun pos => !started || pendingDifference || pos == cursor)
    if let some pos := exact? then
      if row?.isSome then
        fs := fs.push { key := mkKey "stale_exception" [rel, sentence.anchor], msg := s!"{sentence.id}: exception is now redundant: sentence is exact" }
      cursor := pos + ws.size
      started := true
      pendingDifference := false
    else
      differences := differences.push { sentence, cursor, exception? := row?, contiguous := started && !pendingDifference }
      let mut accepted := false
      if let some row := row? then
        let ow := tokens row.ocrText
        if ow.isEmpty then
          -- A reviewed OCR omission consumes no text. Its page is still fixed at the
          -- cursor, with the adjacent page also allowed exactly at a page boundary.
          let here := wordPages[cursor]?.orElse (fun _ => wordPages.back?)
          let before := if cursor > 0 then wordPages[cursor-1]? else none
          accepted := row.editionText == sentence.text && row.pages.size == 1 &&
            (here == row.pages[0]? || before == row.pages[0]?) &&
            (row.pages.zip row.pageDigests).all (fun (p, d) => pages.any (fun pg => pg.num == p && pg.digest == d))
          if accepted then pendingDifference := false
        else if let some pos := (findWords words ow cursor).filter (fun pos => !started || pendingDifference || pos == cursor) then
          accepted := row.editionText == sentence.text && row.pages == spanPages wordPages pos (pos + ow.size) &&
            (row.pages.zip row.pageDigests).all (fun (p, d) => pages.any (fun pg => pg.num == p && pg.digest == d))
          if accepted then
            cursor := pos + ow.size
            started := true
            pendingDifference := false
      if !accepted then
        pendingDifference := true
        fs := fs.push {
          key := mkKey "unreviewed" [rel, sentence.anchor],
          msg := s!"{rel}:{sentence.lineNo}: {sentence.id} has no exact ordered OCR match or current reviewed exception: {clipStr sentence.text 100}" }
  return { out := CoreOut.ofFindings fs, pages, words, wordPages, differences, checked := tr.sentences.size }

def core (inp : CoreIn) (u : BookIUnit) : IO CoreOut := Shared.withTreeInputs inp do
  return (← audit inp u).out

def control : Control := {
  id := "E21", family := "edition", scope := "unit"
  control := "Heath transcription exact after fixed normalization or a reviewed byte-bound exception"
  redWhen := "unreviewed difference, stale exception, or unusable input"
  upstream := "Heath OCR pages, page digest lock and reviewed exceptions"
  release := "all"
  note := "R603 item 3; exact ordered tokens; exceptions (R613.1 table, t-ids) and vol1/MANIFEST.tsv in --heath; keys anchor a sentence by hashAnchor"
  edges := #[{
    id := "heath_transcription", fromPats := #["heath:u"], toPat := "text:u",
    check := "heath_transcription", status := .built, order := 20,
    note := "R603: transcription equals the Source pages after fixed normalization or a reviewed byte-bound exception" }]
  routes := #[{
    check := "heath_transcription", clean := "testdata/chain/E21/clean",
    plant := "testdata/chain/E21/plant-word", target := "text:I.5",
    key := "unreviewed:heath/I/05.md:hfa191ea6e406" }]
  plants := #[
    { check := "heath_transcription", fixture := "testdata/chain/E21/plant-text-missing", target := "text:I.5", key := "input_missing:heath/I/05.md" },
    { check := "heath_transcription", fixture := "testdata/chain/E21/plant-text-unreadable", target := "text:I.5", key := "input_unreadable:heath/I/05.md" },
    { check := "heath_transcription", fixture := "testdata/chain/E21/plant-text-empty", target := "text:I.5", key := "input_empty:heath/I/05.md" },
    { check := "heath_transcription", fixture := "testdata/chain/E21/plant-text-malformed", target := "text:I.5", key := "input_malformed:heath/I/05.md" },
    { check := "heath_transcription", fixture := "testdata/chain/E21/plant-text-truncated", target := "text:I.5", key := "input_malformed:heath/I/05.md" },
    { check := "heath_transcription", fixture := "testdata/chain/E21/plant-text-many", target := "text:I.5", key := "input_malformed:heath/I/05.md" },
    { check := "heath_transcription", fixture := "testdata/chain/E21/plant-source-missing", target := "text:I.5", key := "input_malformed:heath/I/05.md" },
    { check := "heath_transcription", fixture := "testdata/chain/E21/plant-page-missing", target := "text:I.5", key := "input_missing:--heath/vol1/p251.txt" },
    { check := "heath_transcription", fixture := "testdata/chain/E21/plant-second-page-missing", target := "text:I.5", key := "input_missing:--heath/vol1/p252.txt" },
    { check := "heath_transcription", fixture := "testdata/chain/E21/plant-page-unreadable", target := "text:I.5", key := "input_unreadable:--heath/vol1/p251.txt" },
    { check := "heath_transcription", fixture := "testdata/chain/E21/plant-page-nonregular", target := "text:I.5", key := "input_unreadable:--heath/vol1/p251.txt" },
    { check := "heath_transcription", fixture := "testdata/chain/E21/plant-page-empty", target := "text:I.5", key := "input_empty:--heath/vol1/p251.txt" },
    { check := "heath_transcription", fixture := "testdata/chain/E21/plant-page-drift", target := "text:I.5", key := "input_malformed:--heath/vol1/p251.txt" },
    { check := "heath_transcription", fixture := "testdata/chain/E21/plant-lock-missing", target := "text:I.5", key := "input_missing:--heath/vol1/MANIFEST.tsv" },
    { check := "heath_transcription", fixture := "testdata/chain/E21/plant-lock-unreadable", target := "text:I.5", key := "input_unreadable:--heath/vol1/MANIFEST.tsv" },
    { check := "heath_transcription", fixture := "testdata/chain/E21/plant-lock-empty", target := "text:I.5", key := "input_empty:--heath/vol1/MANIFEST.tsv" },
    { check := "heath_transcription", fixture := "testdata/chain/E21/plant-lock-malformed", target := "text:I.5", key := "input_malformed:--heath/vol1/MANIFEST.tsv" },
    { check := "heath_transcription", fixture := "testdata/chain/E21/plant-exceptions-missing", target := "text:I.5", key := "input_missing:--heath/EXCEPTIONS.tsv" },
    { check := "heath_transcription", fixture := "testdata/chain/E21/plant-exceptions-unreadable", target := "text:I.5", key := "input_unreadable:--heath/EXCEPTIONS.tsv" },
    { check := "heath_transcription", fixture := "testdata/chain/E21/plant-exceptions-empty", target := "text:I.5", key := "input_empty:--heath/EXCEPTIONS.tsv" },
    { check := "heath_transcription", fixture := "testdata/chain/E21/plant-exceptions-malformed", target := "text:I.5", key := "input_malformed:--heath/EXCEPTIONS.tsv" },
    { check := "heath_transcription", fixture := "testdata/chain/E21/plant-store-missing", target := "text:I.5", key := "input_missing:--heath" },
    { check := "heath_transcription", fixture := "testdata/chain/E21/plant-stale-exception", target := "text:I.5", key := "stale_exception:heath/I/05.md:hfa191ea6e406" },
    { check := "heath_transcription", fixture := "testdata/chain/E21/plant-exception-unreviewed", target := "text:I.5", key := "input_malformed:--heath/EXCEPTIONS.tsv" },
    { check := "heath_transcription", fixture := "testdata/chain/E21/plant-order", target := "text:I.5", key := "unreviewed:heath/I/05.md:h795498673751" },
    { check := "heath_transcription", fixture := "testdata/chain/E21/plant-deletion", target := "text:I.5", key := "unreviewed:heath/I/05.md:h9adf9ff55f69" },
    -- ADAPT E-e: the same two rows in both orders give the same key (row order is not identity). No blank-line
    -- variant: the table parser refuses a blank row by design (`input_malformed`).
    { check := "heath_transcription", fixture := "testdata/chain/E21/plant-exceptions-order-a", target := "text:I.5", key := "stale_exception:heath/I/05.md:hfa191ea6e406" },
    { check := "heath_transcription", fixture := "testdata/chain/E21/plant-exceptions-order-b", target := "text:I.5", key := "stale_exception:heath/I/05.md:hfa191ea6e406" }
  ]
  inputs := #["heath/I/NN.md", "--heath", "--heath:vol1/pNNN.txt", "--heath:vol1/MANIFEST.tsv", "--heath:EXCEPTIONS.tsv"]
  causes := #["unreviewed", "stale_exception"]
  cores := #[("heath_transcription", .unit core)]
}

end V1.Controls.E21

/-! ## Adapter -/
