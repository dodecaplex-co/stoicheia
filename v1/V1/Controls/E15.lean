import V1.Common
import V1.Reads
import V1.Chain.Inputs
import V1.Controls.Core
import V1.Controls.Adapt

/-!
# E15: commentary quotations found on the Heath page they cite

The GF-01 worked example of a control file (`release/e1v2/INTERFACE.md`). Tier `file`: the core reads the unit's
commentary files and the `--heath` page-text store, and nothing the Lean step makes, so its fixtures run without
`lake`.

The E1 port moved FIX6C's `V1/Chain/Checks.lean` block "12. commentary_quotations"
(including the attribution fixes) with three deltas, each with its own plant:
1. a store that holds no page text (a folder of page images, as every chain run so far passed) is
   `input_empty:--heath`; no store at all, when a quotation needs a page, is `input_missing:--heath`;
2. an absent `mishnah/I/NN.md` or `reading/I/NN.md` is `input_missing:<path>`, never a silent pass;
3. a production run reads Heath's text only from `--heath`, never from the tree it judges (`resolveOutsideInputs`).
M3 / R567 now aligns the quotation's letters and digits with bounded OCR token
edits on those cited pages. Typography comes from Core part 7's Heath.tokens,
also used by E21. R613.1 / R617.2 reviewed grants are read from
--heath/E15-EXCEPTIONS.tsv and bind the exact key, unit, page and quoted tokens.
Every supplied row is checked for staleness even if OCR already matches.
The per-quotation finding keys remain FIX5's (INTERFACE part 4); new stale-row
findings name the commentary path and page and hash the quoted tokens. Store findings come first.
The edge function is made from `core` by `All.lean`: this file writes no `checks`.
-/

namespace V1.Controls.E15

open V1.Chain
open V1.Controls

/-! ## Core -/

private structure HeathQuotation where
  rel : String
  lineNo : Nat
  quoteText : String
  vol : Nat
  pages : Array Nat
  uncheckedReason? : Option String := none
  deriving Inhabited

private def heathCiteRx : Base.Regex.Pattern :=
  Base.Regex.const "vol\\.\\s*(\\d+),\\s*pp?\\.\\s*(\\d+)(?:\\s*[–-]\\s*(\\d+))?(?:\\s*,\\s*(\\d+))?"

private def nonParenHeathCiteRx : Base.Regex.Pattern :=
  Base.Regex.const "Heath,?\\s+vol\\.\\s*(\\d+),\\s*pp?\\.\\s*(\\d+)(?:\\s*[–-]\\s*(\\d+))?(?:\\s*,\\s*(\\d+))?"

private def badHeathVolRx : Base.Regex.Pattern :=
  Base.Regex.const "Heath,?\\s+vol\\."

private def heathSubjQuoteVerbRx : Base.Regex.Pattern :=
  Base.Regex.const "Heath\\s+(?:writes|says|translates|remarks|explains|asks|observes|reports|replies|adds|answers|notes|recalls|quotes|calls|points|comments|argues)\\b"

private def heathInvertedQuoteVerbRx : Base.Regex.Pattern :=
  Base.Regex.const "(?:[Ww]rites|[Ss]ays|[Tt]ranslates|[Rr]emarks|[Ee]xplains|[Aa]sks|[Oo]bserves|[Rr]eports|[Rr]eplies|[Aa]dds|[Aa]nswers|[Nn]otes|[Rr]ecalls|[Qq]uotes|[Cc]alls|[Pp]oints|[Cc]omments|[Aa]rgues)\\s+Heath\\b"

private def heathQuoteVerbRx : Base.Regex.Pattern :=
  Base.Regex.const "(?:Heath\\s+(?:writes|says|translates|remarks|explains|asks|observes|reports|replies|adds|answers|notes|recalls|quotes|calls|points|comments|argues)|(?:[Ww]rites|[Ss]ays|[Tt]ranslates|[Rr]emarks|[Ee]xplains|[Aa]sks|[Oo]bserves|[Rr]eports|[Rr]eplies|[Aa]dds|[Aa]nswers|[Nn]otes|[Rr]ecalls|[Qq]uotes|[Cc]alls|[Pp]oints|[Cc]omments|[Aa]rgues)\\s+Heath)\\b"

private def normalizeCurlyDouble (s : String) : String :=
  (s.replace "“" "\"").replace "”" "\""

private def normalizeCurly (s : String) : String :=
  ((s.replace "“" "\"").replace "”" "\"").replace "’" "'" |>.replace "‘" "'"

private def foldForQuoteMatch (s : String) : String :=
  let cleaned := ((normalizeCurly s).replace "*" "").replace "—" " " |>.replace "–" "-"
  (wsCollapse cleaned).toLower

private def quoteStableHash (s : String) : String :=
  String.ofList ((Base.Sha256.digest (foldForQuoteMatch s).toUTF8).toList.take 12)

private def splitQuoteSegments (q : String) : Array String := Id.run do
  let mut parts : Array String := #[]
  for p1 in q.splitOn "…" do
    for p2 in p1.splitOn "..." do
      let f := trimStr p2
      if !f.isEmpty then parts := parts.push f
  return parts

private def isAbbrevBeforeDot (cs : Array Char) (dotIdx : Nat) : Bool := Id.run do
  if dotIdx == 0 then return false
  let mut i := dotIdx
  while i > 0 && cs[i - 1]!.isAlpha do i := i - 1
  let word := String.ofList (cs.extract i dotIdx).toList
  if word.isEmpty then return false
  if word.length == 1 && word.toList.head!.isUpper then return true
  if ["I", "II", "III", "IV", "VI", "vol", "p", "pp", "ed", "Prop", "Def", "Post", "Eucl", "MS", "cf"].contains word then
    return true
  return false

private def isWordChar (c : Char) : Bool :=
  c.isAlphanum || (c.toNat >= 0xC0 && c.toNat < 0x2000 && c != '×' && c != '÷')

private def isInternalApostrophe (cs : Array Char) (idx : Nat) : Bool :=
  idx > 0 && idx + 1 < cs.size && isWordChar cs[idx - 1]! && isWordChar cs[idx + 1]!

private def isOpeningStraightSingleQuote (cs : Array Char) (idx endBound : Nat) : Bool :=
  idx < endBound && cs[idx]! == '\'' &&
  (idx == 0 || !isWordChar cs[idx - 1]!) &&
  idx + 1 < endBound && !cs[idx + 1]!.isWhitespace

private def isClosingStraightSingleQuote (cs : Array Char) (idx openIdx endBound : Nat) : Bool :=
  idx > openIdx + 1 && idx < endBound && cs[idx]! == '\'' &&
  !isInternalApostrophe cs idx &&
  !cs[idx - 1]!.isWhitespace &&
  (idx + 1 >= endBound || !isWordChar cs[idx + 1]!)

private def decodeNamedHtmlEntity (name : String) : Option Char :=
  match name with
  | "quot" | "QUOT" | "ldquo" | "rdquo" | "rdquor"
  | "OpenCurlyDoubleQuote" | "CloseCurlyDoubleQuote" | "Prime" => some '"'
  | "lsquo" | "OpenCurlyQuote" => some '‘'
  | "rsquo" | "rsquor" | "CloseCurlyQuote" => some '’'
  | "apos" | "prime" => some '\''
  | "laquo" => some '«'
  | "raquo" => some '»'
  | "lsaquo" => some '‹'
  | "rsaquo" => some '›'
  | "bdquo" | "ldquor" => some '„'
  | "sbquo" | "lsquor" => some '‚'
  | "amp" | "AMP" => some '&'
  | "ndash" => some '–'
  | "mdash" => some '—'
  | "hellip" => some '…'
  | "nbsp" => some ' '
  | _ => none

private def parseHexNat? (s : String) : Option Nat := Id.run do
  if s.isEmpty then return none
  let mut n : Nat := 0
  for c in s.toList do
    let d? : Option Nat :=
      if c >= '0' && c <= '9' then some (c.toNat - '0'.toNat)
      else if c >= 'a' && c <= 'f' then some (10 + c.toNat - 'a'.toNat)
      else if c >= 'A' && c <= 'F' then some (10 + c.toNat - 'A'.toNat)
      else none
    match d? with
    | none => return none
    | some d =>
      if n > 0x10FFFF then return none
      n := n * 16 + d
  return some n

private def decodeHtmlEntityAt (cs : Array Char) (idx : Nat) : Option (Char × Nat) := Id.run do
  if idx + 2 >= cs.size || cs[idx]! != '&' then return none
  let mut j := idx + 1
  while j < cs.size && j < idx + 32 && cs[j]! != ';' && !cs[j]!.isWhitespace do
    j := j + 1
  if j >= cs.size || cs[j]! != ';' || j == idx + 1 then return none
  let body := String.ofList (cs.extract (idx + 1) j).toList
  if body.startsWith "#" then
    let numPart := String.ofList (body.toList.drop 1)
    let cp? : Option Nat :=
      if numPart.startsWith "x" || numPart.startsWith "X" then
        parseHexNat? (String.ofList (numPart.toList.drop 1))
      else if !numPart.isEmpty && numPart.toList.all Char.isDigit then
        numPart.toNat?
      else none
    match cp? with
    | some cp =>
      if cp > 0 && cp <= 0x10FFFF && !(cp >= 0xD800 && cp <= 0xDFFF) then
        let ch := if cp == 0x201C || cp == 0x201D then '"' else Char.ofNat cp
        return some (ch, j + 1)
      else return none
    | none => return none
  else
    match decodeNamedHtmlEntity body with
    | some ch => return some (ch, j + 1)
    | none => return none

private def matchHtmlInlineEmTag (cs : Array Char) (idx : Nat) : Option Nat := Id.run do
  if idx >= cs.size || cs[idx]! != '<' then return none
  let mut j := idx + 1
  while j < cs.size && cs[j]! != '>' && j < idx + 16 do j := j + 1
  if j >= cs.size || cs[j]! != '>' then return none
  let tag := (trimStr (String.ofList (cs.extract (idx + 1) j).toList)).toLower
  if ["em", "/em", "strong", "/strong", "i", "/i", "b", "/b"].contains tag then
    return some (j + 1)
  return none

/-- Render Markdown inline formatting (bold, italics, inline links/images, HTML emphasis,
    character references, and quote backslash escapes) to visible inline text while
    preserving code spans and math spans verbatim. -/
private partial def mdInlineVisibleText (s : String) : String := Id.run do
  let cs := s.toList.toArray
  let mut out : Array Char := #[]
  let mut i := 0
  while i < cs.size do
    let c := cs[i]!
    -- Preserve inline code spans verbatim
    if c == '`' then
      let mut tickCount := 0
      while i + tickCount < cs.size && cs[i + tickCount]! == '`' do
        tickCount := tickCount + 1
      let mut j := i + tickCount
      let mut found := false
      while j + tickCount <= cs.size do
        let mut allTicks := true
        for t in [:tickCount] do
          if cs[j + t]! != '`' then allTicks := false; break
        if allTicks then
          for p in [i : j + tickCount] do out := out.push cs[p]!
          i := j + tickCount
          found := true
          break
        j := j + 1
      if found then continue
      for t in [:tickCount] do out := out.push cs[i + t]!
      i := i + tickCount
      continue
    -- Preserve inline math `$...$` verbatim
    if c == '$' then
      let mut j := i + 1
      while j < cs.size && cs[j]! != '$' do j := j + 1
      if j < cs.size then
        for p in [i : j + 1] do out := out.push cs[p]!
        i := j + 1
        continue
    -- CommonMark backslash escapes for quotation marks
    if c == '\\' && i + 1 < cs.size && (cs[i + 1]! == '"' || cs[i + 1]! == '\'') then
      out := out.push cs[i + 1]!
      i := i + 2
      continue
    -- Hole 4: decode HTML/Markdown character references (`&quot;`, `&#34;`, `&#x201c;`, `&laquo;`, etc.)
    if c == '&' then
      if let some (ch, nextI) := decodeHtmlEntityAt cs i then
        out := out.push ch
        i := nextI
        continue
    -- Markdown image `![alt](url)` or link `[label](url)` -> visible text of label
    if c == '[' || (c == '!' && i + 1 < cs.size && cs[i + 1]! == '[') then
      let lStart := if c == '!' then i + 1 else i
      let mut j := lStart + 1
      let mut bDepth : Nat := 1
      while j < cs.size && bDepth > 0 do
        if cs[j]! == '[' then bDepth := bDepth + 1
        else if cs[j]! == ']' then bDepth := bDepth - 1
        j := j + 1
      if bDepth == 0 && j < cs.size && cs[j]! == '(' then
        let mut k := j + 1
        let mut pDepth : Nat := 1
        while k < cs.size && pDepth > 0 do
          if cs[k]! == '(' then pDepth := pDepth + 1
          else if cs[k]! == ')' then pDepth := pDepth - 1
          k := k + 1
        if pDepth == 0 then
          let labelRaw := String.ofList (cs.extract (lStart + 1) (j - 1)).toList
          let labelVis := mdInlineVisibleText labelRaw
          for ch in labelVis.toList do out := out.push ch
          i := k
          continue
    -- Strip HTML emphasis tags `<em>`, `<strong>`, `<i>`, `<b>`
    if c == '<' then
      if let some nextI := matchHtmlInlineEmTag cs i then
        i := nextI
        continue
    -- Strip Markdown `*` emphasis delimiters
    if c == '*' then
      i := i + 1
      continue
    -- Strip Markdown `_` emphasis delimiters unless strictly internal between word characters
    if c == '_' then
      let prevWord := i > 0 && isWordChar cs[i - 1]!
      let nextWord := i + 1 < cs.size && isWordChar cs[i + 1]!
      if !(prevWord && nextWord) then
        i := i + 1
        continue
    out := out.push c
    i := i + 1
  return wsCollapse (String.ofList out.toList)

private def sentenceBoundsAround (cs : Array Char) (pos : Nat) : Nat × Nat := Id.run do
  let mut sentStart := 0
  let mut inDQ := false
  let mut inSQ := false
  let mut inStraightSQ := false
  let mut straightSQOpen : Nat := 0
  let mut pDepth : Nat := 0
  let mut i := 0
  let bound := min pos cs.size
  while i < bound do
    let c := cs[i]!
    if c == '"' && !inSQ && !inStraightSQ then inDQ := !inDQ
    else if c == '‘' && !inDQ && !inStraightSQ then inSQ := true
    else if c == '’' && inSQ && !isInternalApostrophe cs i then inSQ := false
    else if c == '\'' && !inDQ && !inSQ then
      if !inStraightSQ && isOpeningStraightSingleQuote cs i cs.size then
        inStraightSQ := true; straightSQOpen := i
      else if inStraightSQ && isClosingStraightSingleQuote cs i straightSQOpen cs.size then
        inStraightSQ := false
    else if !inDQ && !inSQ && !inStraightSQ then
      if c == '(' then pDepth := pDepth + 1
      else if c == ')' && pDepth > 0 then pDepth := pDepth - 1
      else if pDepth == 0 && (c == '.' || c == '?' || c == '!') && i + 1 < cs.size && cs[i + 1]! == ' ' then
        if c != '.' || !isAbbrevBeforeDot cs i then
          sentStart := i + 2
    i := i + 1
  let mut sentEnd := cs.size
  inDQ := false
  inSQ := false
  inStraightSQ := false
  straightSQOpen := 0
  pDepth := 0
  let mut j := sentStart
  while j < cs.size do
    let c := cs[j]!
    if c == '"' && !inSQ && !inStraightSQ then inDQ := !inDQ
    else if c == '‘' && !inDQ && !inStraightSQ then inSQ := true
    else if c == '’' && inSQ && !isInternalApostrophe cs j then inSQ := false
    else if c == '\'' && !inDQ && !inSQ then
      if !inStraightSQ && isOpeningStraightSingleQuote cs j cs.size then
        inStraightSQ := true; straightSQOpen := j
      else if inStraightSQ && isClosingStraightSingleQuote cs j straightSQOpen cs.size then
        inStraightSQ := false
    else if !inDQ && !inSQ && !inStraightSQ then
      if c == '(' then pDepth := pDepth + 1
      else if c == ')' && pDepth > 0 then pDepth := pDepth - 1
      else if j >= pos && pDepth == 0 && (c == '.' || c == '?' || c == '!') then
        if j + 1 >= cs.size || cs[j + 1]! == ' ' then
          if c != '.' || !isAbbrevBeforeDot cs j then
            sentEnd := j + 1
            break
    j := j + 1
  return (sentStart, sentEnd)

private structure ExtractedQuote where
  startIdx : Nat
  endIdx : Nat
  text : String
  deriving Inhabited

private def extractQuoteSpansInRange (cs : Array Char) (lo hi : Nat) : Array ExtractedQuote := Id.run do
  let mut quotes : Array ExtractedQuote := #[]
  let mut j := lo
  let endBound := min hi cs.size
  while j < endBound do
    if cs[j]! == '`' then
      let mut k := j + 1
      while k < endBound && cs[k]! != '`' do k := k + 1
      j := if k < endBound then k + 1 else endBound
      continue
    if cs[j]! == '"' then
      let mut k := j + 1
      while k < endBound && cs[k]! != '"' do k := k + 1
      if k < endBound then
        let inner := String.ofList (cs.extract (j + 1) k).toList
        if !(trimStr inner).isEmpty then
          quotes := quotes.push { startIdx := j, endIdx := k + 1, text := inner }
        j := k + 1
        continue
    else if cs[j]! == '‘' then
      let mut k := j + 1
      while k < endBound do
        if cs[k]! == '’' && !isInternalApostrophe cs k then break
        k := k + 1
      if k < endBound then
        let inner := String.ofList (cs.extract (j + 1) k).toList
        if !(trimStr inner).isEmpty then
          quotes := quotes.push { startIdx := j, endIdx := k + 1, text := inner }
        j := k + 1
        continue
    else if isOpeningStraightSingleQuote cs j endBound then
      let mut k := j + 1
      while k < endBound do
        if isClosingStraightSingleQuote cs k j endBound then break
        k := k + 1
      if k < endBound then
        let inner := String.ofList (cs.extract (j + 1) k).toList
        if !(trimStr inner).isEmpty then
          quotes := quotes.push { startIdx := j, endIdx := k + 1, text := inner }
        j := k + 1
        continue
    j := j + 1
  return quotes

private structure UnsupportedQuoteSpan where
  startIdx : Nat
  text : String
  deriving Inhabited

/-- Detect unsupported attributed quotation forms (guillemets, HTML `<q>`/`<blockquote>`,
    low-9/CJK quotation marks, or unclosed quotes) so they become `unchecked` instead of disappearing. -/
private def findUnsupportedQuotationSpans (cs : Array Char) (lo hi : Nat) : Array UnsupportedQuoteSpan := Id.run do
  let mut out : Array UnsupportedQuoteSpan := #[]
  let mut j := lo
  let endBound := min hi cs.size
  while j < endBound do
    let c := cs[j]!
    if c == '`' then
      let mut k := j + 1
      while k < endBound && cs[k]! != '`' do k := k + 1
      j := if k < endBound then k + 1 else endBound
      continue
    -- Skip valid supported double quotes; flag unclosed double quote
    if c == '"' then
      let mut k := j + 1
      while k < endBound && cs[k]! != '"' do k := k + 1
      if k < endBound then
        j := k + 1
        continue
      else
        let txt := trimStr (String.ofList (cs.extract (j + 1) endBound).toList)
        out := out.push { startIdx := j, text := if txt.isEmpty then "unclosed double quote" else txt }
        break
    -- Skip valid curly single quotes; flag unclosed curly single quote
    if c == '‘' then
      let mut k := j + 1
      while k < endBound do
        if cs[k]! == '’' && !isInternalApostrophe cs k then break
        k := k + 1
      if k < endBound then
        j := k + 1
        continue
      else
        let txt := trimStr (String.ofList (cs.extract (j + 1) endBound).toList)
        out := out.push { startIdx := j, text := if txt.isEmpty then "unclosed curly quote" else txt }
        break
    -- Skip valid straight single quotes; flag unclosed opening straight single quote
    if isOpeningStraightSingleQuote cs j endBound then
      let mut k := j + 1
      while k < endBound do
        if isClosingStraightSingleQuote cs k j endBound then break
        k := k + 1
      if k < endBound then
        j := k + 1
        continue
      else
        let txt := trimStr (String.ofList (cs.extract (j + 1) endBound).toList)
        out := out.push { startIdx := j, text := if txt.isEmpty then "unclosed single quote" else txt }
        break
    -- Unsupported quote pairs: guillemets `«...»`, `‹...›`, CJK `「...」`, `『...』`, low-9 `„...“`, `‚...’`
    let pairClose? : Option Char :=
      if c == '«' then some '»'
      else if c == '‹' then some '›'
      else if c == '「' then some '」'
      else if c == '『' then some '』'
      else if c == '„' then some '"'
      else if c == '‚' then some '’'
      else none
    if let some closeCh := pairClose? then
      let mut k := j + 1
      while k < endBound && cs[k]! != closeCh do k := k + 1
      let inner := trimStr (String.ofList (cs.extract (j + 1) (min k endBound)).toList)
      out := out.push { startIdx := j, text := if inner.isEmpty then String.ofList [c] else inner }
      j := if k < endBound then k + 1 else endBound
      continue
    -- Undecoded or malformed quote-like HTML character references fail closed as `unchecked`
    if c == '&' then
      let mut semi := j + 1
      while semi < endBound && semi < j + 32 && cs[semi]! != ';' && !cs[semi]!.isWhitespace do
        semi := semi + 1
      if semi < endBound && cs[semi]! == ';' && semi > j + 1 then
        let bodyLow := (String.ofList (cs.extract (j + 1) semi).toList).toLower
        if bodyLow.startsWith "#" || containsSub bodyLow "quo" || containsSub bodyLow "apos" then
          let rawEnt := String.ofList (cs.extract j (semi + 1)).toList
          out := out.push { startIdx := j, text := rawEnt }
          j := semi + 1
          continue
    -- Unsupported HTML `<q>...</q>` or `<blockquote>...</blockquote>`
    if c == '<' then
      let tailLow := (String.ofList (cs.extract j (min (j + 16) endBound)).toList).toLower
      if tailLow.startsWith "<q>" || tailLow.startsWith "<q " then
        let mut gt := j + 2
        while gt < endBound && cs[gt]! != '>' do gt := gt + 1
        let restStr := String.ofList (cs.extract (min (gt + 1) endBound) endBound).toList
        let restLow := restStr.toLower
        let inner := match findSubFrom restLow.toList.toArray "</q>".toList.toArray 0 with
          | some p => trimStr (String.ofList (restStr.toList.take p))
          | none => trimStr restStr
        let advance := match findSubFrom restLow.toList.toArray "</q>".toList.toArray 0 with
          | some p => min (gt + 1) endBound + p + 4
          | none => endBound
        out := out.push { startIdx := j, text := if inner.isEmpty then "<q>" else inner }
        j := advance
        continue
      if tailLow.startsWith "<blockquote>" || tailLow.startsWith "<blockquote " then
        let mut gt := j + 11
        while gt < endBound && cs[gt]! != '>' do gt := gt + 1
        let restStr := String.ofList (cs.extract (min (gt + 1) endBound) endBound).toList
        let restLow := restStr.toLower
        let inner := match findSubFrom restLow.toList.toArray "</blockquote>".toList.toArray 0 with
          | some p => trimStr (String.ofList (restStr.toList.take p))
          | none => trimStr restStr
        let advance := match findSubFrom restLow.toList.toArray "</blockquote>".toList.toArray 0 with
          | some p => min (gt + 1) endBound + p + 13
          | none => endBound
        out := out.push { startIdx := j, text := if inner.isEmpty then "<blockquote>" else inner }
        j := advance
        continue
    j := j + 1
  return out

private structure ParsedHeathCite where
  startIdx : Nat
  endIdx : Nat
  vol : Nat
  pages : Array Nat
  malformed : Bool := false
  deriving Inhabited

private def pagesFromMatch (m : Base.Regex.Match) : Option (Nat × Array Nat) :=
  let vol := ((m.caps[0]?.join).bind (fun s => (Base.text s).toNat?)).getD 0
  let p1 := ((m.caps[1]?.join).bind (fun s => (Base.text s).toNat?)).getD 0
  let p2 := ((m.caps[2]?.join).bind (fun s => (Base.text s).toNat?)).getD p1
  let p3? := (m.caps[3]?.join).bind (fun s => (Base.text s).toNat?)
  if vol > 0 && p1 > 0 then
    let pages := Id.run do
      let mut ps : Array Nat := #[]
      for p in [p1 : min p2 (p1 + 10) + 1] do ps := ps.push p
      if let some p3 := p3? then
        if !ps.contains p3 then ps := ps.push p3
      return ps
    some (vol, pages)
  else none

private def parseBlockHeathCites (blockText : String) : Array ParsedHeathCite := Id.run do
  let cs := blockText.toList.toArray
  let mut out : Array ParsedHeathCite := #[]
  let mut parenSpans : Array (Nat × Nat) := #[]
  let mut i := 0
  while i < cs.size do
    if cs[i]! == '(' then
      let mut j := i + 1
      let mut depth := 1
      while j < cs.size && depth > 0 do
        if cs[j]! == '(' then depth := depth + 1
        else if cs[j]! == ')' then depth := depth - 1
        j := j + 1
      if depth == 0 then
        parenSpans := parenSpans.push (i, j)
        let inner := String.ofList (cs.extract (i + 1) (j - 1)).toList
        if let some (mStart, m) := Base.Regex.search heathCiteRx (Base.str inner) then
          let prefixBefore := trimStr (String.ofList (inner.toList.take mStart))
          let isHeath := prefixBefore.isEmpty || containsSub prefixBefore "Heath"
          if isHeath then
            if let some (vol, pages) := pagesFromMatch m then
              out := out.push { startIdx := i, endIdx := j, vol, pages }
            else
              out := out.push { startIdx := i, endIdx := j, vol := 0, pages := #[], malformed := true }
        else if (containsSub inner "vol.") && (containsSub inner "Heath" || (trimStr inner).startsWith "vol.") then
          out := out.push { startIdx := i, endIdx := j, vol := 0, pages := #[], malformed := true }
        i := j
        continue
    i := i + 1

  let inParens := fun (pos : Nat) => parenSpans.any fun (a, b) => pos >= a && pos < b
  let mut curOff := 0
  let normLen := cs.size
  while curOff < normLen do
    let sliceStr := String.ofList (cs.extract curOff normLen).toList
    match Base.Regex.search nonParenHeathCiteRx (Base.str sliceStr) with
    | none => break
    | some (relStart, m) =>
      let absStart := curOff + relStart
      let absEnd := curOff + max (relStart + 1) m.pos
      if !inParens absStart then
        match pagesFromMatch m with
        | some (vol, pages) =>
          out := out.push { startIdx := absStart, endIdx := absEnd, vol, pages }
        | none =>
          out := out.push { startIdx := absStart, endIdx := absEnd, vol := 0, pages := #[], malformed := true }
      curOff := absEnd

  let mut badOff := 0
  while badOff < normLen do
    let sliceStr := String.ofList (cs.extract badOff normLen).toList
    match Base.Regex.search badHeathVolRx (Base.str sliceStr) with
    | none => break
    | some (relStart, m) =>
      let absStart := badOff + relStart
      let absEnd := badOff + max (relStart + 1) m.pos
      if !inParens absStart then
        let covered := out.any fun c => absStart >= c.startIdx && absStart <= c.endIdx
        if !covered then
          out := out.push { startIdx := absStart, endIdx := absEnd, vol := 0, pages := #[], malformed := true }
      badOff := absEnd

  return out.qsort (fun a b => a.startIdx < b.startIdx)

private inductive MdBlockKind
  | paragraph
  | blockquote
  deriving BEq, Inhabited

private structure MdBlock where
  kind : MdBlockKind
  lineNo : Nat
  text : String
  deriving Inhabited

private def stripBlockquotePrefixes (s : String) : String := Id.run do
  let mut cur := trimStr s
  while cur.startsWith ">" do
    cur := trimStr (String.ofList cur.toList.tail!)
  return cur

private def stripHeadingPrefix (s : String) : String := Id.run do
  let mut cur := trimStr s
  while cur.startsWith "#" do
    cur := String.ofList cur.toList.tail!
  return trimStr cur

private def stripListItemPrefix? (s : String) : Option String :=
  if s.startsWith "- " || s.startsWith "* " || s.startsWith "+ " then
    some (trimStr (String.ofList (s.toList.drop 2)))
  else none

private def parseMdBlocks (rawText : String) : Array MdBlock := Id.run do
  let lines := ((rawText.replace "\r\n" "\n").splitOn "\n").toArray
  let mut blocks : Array MdBlock := #[]
  let mut curKind? : Option MdBlockKind := none
  let mut curStart : Nat := 0
  let mut curLines : Array String := #[]
  let mut inFence := false

  let flush := fun (bs : Array MdBlock) (k? : Option MdBlockKind) (st : Nat) (ls : Array String) =>
    match k? with
    | none => bs
    | some k =>
      let joined := wsCollapse (" ".intercalate ls.toList)
      if joined.isEmpty then bs else bs.push { kind := k, lineNo := st, text := normalizeCurlyDouble joined }

  for idx in [:lines.size] do
    let ln1 := idx + 1
    let t := trimStr lines[idx]!
    if t.startsWith "```" || t.startsWith "~~~" then
      blocks := flush blocks curKind? curStart curLines
      curKind? := none; curLines := #[]
      inFence := !inFence
      continue
    if inFence then continue
    if t.isEmpty || t == "---" || t == "***" then
      blocks := flush blocks curKind? curStart curLines
      curKind? := none; curLines := #[]
      continue
    if t.startsWith "#" then
      blocks := flush blocks curKind? curStart curLines
      curKind? := none; curLines := #[]
      let hText := stripHeadingPrefix t
      if !hText.isEmpty then
        blocks := blocks.push { kind := .paragraph, lineNo := ln1, text := normalizeCurlyDouble hText }
      continue
    if let some itemText := stripListItemPrefix? t then
      blocks := flush blocks curKind? curStart curLines
      curKind? := some .paragraph; curStart := ln1; curLines := #[itemText]
      continue
    let isBQ := t.startsWith ">"
    let lineKind := if isBQ then MdBlockKind.blockquote else MdBlockKind.paragraph
    let cleaned := if isBQ then stripBlockquotePrefixes t else t
    match curKind? with
    | some k =>
      if k == lineKind then
        curLines := curLines.push cleaned
      else
        blocks := flush blocks curKind? curStart curLines
        curKind? := some lineKind; curStart := ln1; curLines := #[cleaned]
    | none =>
      curKind? := some lineKind; curStart := ln1; curLines := #[cleaned]
  blocks := flush blocks curKind? curStart curLines
  return blocks

private def stripOuterQuotes (s : String) : String :=
  let t := trimStr s
  let noOpen :=
    if t.startsWith "\"" || t.startsWith "‘" || t.startsWith "'" then String.ofList t.toList.tail! else t
  let t2 := trimStr noOpen
  if t2.endsWith "\"" || t2.endsWith "’" || t2.endsWith "'" then trimStr (String.ofList t2.toList.dropLast) else t2

private def stripTrailingHeathCite (s : String) (cites : Array ParsedHeathCite) : String := Id.run do
  let mut cut := s.length
  if let some last := cites.back? then
    if last.endIdx + 6 >= s.length then
      cut := last.startIdx
  return stripOuterQuotes (String.ofList (s.toList.take cut))

/-- Hole 4: strip a paragraph-initial bold Mishnah section-title opener (`**"Title."** Prose...`)
    ONLY when it is an established, unattributed title:
    1. followed by a new sentence starting with an uppercase letter, AND
    2. the prefix of that first sentence before its own first quotation (if any) does NOT attribute
       the opener to Heath (no pre-quote Heath citation, no inverted `<Verb> Heath`, and no
       subject-first `Heath <verb>` except one directly introducing that following quotation). -/
private def stripLeadingBoldSectionTitle (s : String) : String := Id.run do
  let cs := s.toList.toArray
  if cs.size < 8 then return s
  if !(cs[0]! == '*' && cs[1]! == '*' && (cs[2]! == '"' || cs[2]! == '‘')) then return s
  let closeQ := if cs[2]! == '"' then '"' else '’'
  let mut k := 3
  while k < cs.size do
    if cs[k]! == closeQ && (closeQ == '"' || !isInternalApostrophe cs k) then break
    k := k + 1
  if k + 3 >= cs.size then return s
  let beforeQ := cs[k - 1]!
  if !(beforeQ == '.' || beforeQ == '?' || beforeQ == '!') then return s
  if !(cs[k + 1]! == '*' && cs[k + 2]! == '*') then return s
  if !cs[k + 3]!.isWhitespace then return s
  let rest := trimStr (String.ofList (cs.extract (k + 3) cs.size).toList)
  match rest.toList.head? with
  | none => return s
  | some c0 =>
    if !c0.isUpper then return s
  let restVis := mdInlineVisibleText rest
  let restCs := restVis.toList.toArray
  let (s0, s1) := sentenceBoundsAround restCs 0
  let firstSent := String.ofList (restCs.extract s0 s1).toList
  let firstCs := firstSent.toList.toArray
  let ownQuotes := extractQuoteSpansInRange firstCs 0 firstCs.size
  let ownUnsup := findUnsupportedQuotationSpans firstCs 0 firstCs.size
  let hasOwnQuote := !ownQuotes.isEmpty || !ownUnsup.isEmpty
  let mut firstQuotePos := firstCs.size
  for q in ownQuotes do
    if q.startIdx < firstQuotePos then firstQuotePos := q.startIdx
  for uq in ownUnsup do
    if uq.startIdx < firstQuotePos then firstQuotePos := uq.startIdx
  let preQuote := String.ofList (firstCs.extract 0 firstQuotePos).toList
  -- Any Heath citation or inverted attribution verb before the sentence's own first quote
  -- attributes the bold opener itself, even when another quotation appears later in the sentence.
  if !(parseBlockHeathCites preQuote).isEmpty then
    return s
  if (Base.Regex.search heathInvertedQuoteVerbRx (Base.str preQuote)).isSome then
    return s
  if !hasOwnQuote then
    if containsSub firstSent "Heath" || !(parseBlockHeathCites firstSent).isEmpty ||
       (Base.Regex.search heathQuoteVerbRx (Base.str firstSent)).isSome then
      return s
    return rest
  -- When the first sentence has its own quote, a subject-first `Heath <verb>` before that quote
  -- must directly introduce that quote (e.g. `Heath notes: "..."` or `Literally, Heath notes, it is "..."`),
  -- never attribute the opener (e.g. `Heath writes, who also writes "..."` or `So Heath writes: "..."`).
  if let some (mStart, m) := Base.Regex.search heathSubjQuoteVerbRx (Base.str preQuote) then
    let preCs := preQuote.toList.toArray
    let beforeLow := (trimStr (String.ofList (preCs.extract 0 mStart).toList)).toLower
    let afterLow := (trimStr (String.ofList (preCs.extract m.pos preCs.size).toList)).toLower
    -- A prefix such as "This," points back to the opener.  Only these established
    -- direct introductions justify discarding a title before a different quotation.
    let directLead := beforeLow.isEmpty || beforeLow == "literally,"
    let introducesOwnQuote := directLead &&
      (afterLow == "" || afterLow == ":" || afterLow == "that" ||
       (!beforeLow.isEmpty && afterLow == ", it is"))
    if !introducesOwnQuote then
      return s
  else if containsSub preQuote "Heath" then
    -- A narrative about Heath's reasoning can introduce its own quotation;
    -- it does not attribute the preceding section title. Possessive and
    -- retrospective attributions ("These are Heath's words") stay checked.
    if !(trimStr preQuote).startsWith "Heath thinks " then return s
  return rest

private def extractFileQuotations (rel text : String) : Array HeathQuotation := Id.run do
  let rawBlocks := parseMdBlocks text
  let blocks := rawBlocks.map fun b =>
    let stripped := if b.kind == .paragraph then stripLeadingBoldSectionTitle b.text else b.text
    { b with text := mdInlineVisibleText stripped }
  let blockCites := blocks.map fun b => parseBlockHeathCites b.text
  let mut out : Array HeathQuotation := #[]
  let mut usedPreCiteForBQ : Std.HashSet Nat := {}

  for bIdx in [:blocks.size] do
    let b := blocks[bIdx]!
    let cites := blockCites[bIdx]!
    if b.kind == .blockquote then
      if !cites.isEmpty then
        for c in cites do
          if c.malformed then
            out := out.push { rel, lineNo := b.lineNo, quoteText := "", vol := 0, pages := #[], uncheckedReason? := some "malformed Heath citation in blockquote" }
          else
            let qBody := stripTrailingHeathCite b.text cites
            if !qBody.isEmpty then
              out := out.push { rel, lineNo := b.lineNo, quoteText := qBody, vol := c.vol, pages := c.pages }
      else
        let prevPaired := if bIdx > 0 && blocks[bIdx - 1]!.kind == .paragraph then
            let prevB := blocks[bIdx - 1]!
            let prevCites := blockCites[bIdx - 1]!
            if let some tailC := prevCites.back? then
              if (trimStr prevB.text).endsWith ":" || tailC.endIdx + 4 >= prevB.text.length then
                if tailC.malformed then some (true, tailC) else some (false, tailC)
              else none
            else none
          else none
        match prevPaired with
        | some (true, _) =>
          out := out.push { rel, lineNo := b.lineNo, quoteText := "", vol := 0, pages := #[], uncheckedReason? := some "malformed Heath citation before blockquote" }
        | some (false, c) =>
          usedPreCiteForBQ := usedPreCiteForBQ.insert (bIdx - 1)
          let qBody := stripOuterQuotes b.text
          if !qBody.isEmpty then
            out := out.push { rel, lineNo := b.lineNo, quoteText := qBody, vol := c.vol, pages := c.pages }
        | none =>
          let nextPaired := if bIdx + 1 < blocks.size && blocks[bIdx + 1]!.kind == .paragraph then
              let nb := blocks[bIdx + 1]!
              let ncites := blockCites[bIdx + 1]!
              if !ncites.isEmpty && nb.text.length <= 64 then ncites[0]? else none
            else none
          match nextPaired with
          | some nc =>
            if nc.malformed then
              out := out.push { rel, lineNo := b.lineNo, quoteText := "", vol := 0, pages := #[], uncheckedReason? := some "malformed Heath citation after blockquote" }
            else
              let qBody := stripOuterQuotes b.text
              if !qBody.isEmpty then
                out := out.push { rel, lineNo := b.lineNo, quoteText := qBody, vol := nc.vol, pages := nc.pages }
          | none =>
            let mentionsHeath := containsSub b.text "Heath" ||
              (bIdx > 0 && containsSub blocks[bIdx - 1]!.text "Heath") ||
              (bIdx + 1 < blocks.size && containsSub blocks[bIdx + 1]!.text "Heath")
            if mentionsHeath then
              out := out.push { rel, lineNo := b.lineNo, quoteText := "", vol := 0, pages := #[], uncheckedReason? := some "Heath blockquote without volume/page citation" }
    else
      let cs := b.text.toList.toArray
      let allQuotes := extractQuoteSpansInRange cs 0 cs.size
      let unsupported := findUnsupportedQuotationSpans cs 0 cs.size
      let mut covered : Array Bool := Array.replicate allQuotes.size false
      let mut reportedUnsup : Std.HashSet Nat := {}
      let mut prevEnd := 0
      for cIdx in [:cites.size] do
        let c := cites[cIdx]!
        if c.malformed then
          out := out.push { rel, lineNo := b.lineNo, quoteText := "", vol := 0, pages := #[], uncheckedReason? := some "malformed Heath citation" }
          prevEnd := c.endIdx
          continue
        let (sentStart, sentEnd) := sentenceBoundsAround cs c.startIdx
        let loSame := max prevEnd sentStart
        let mut matchedIdxs : Array Nat := #[]
        for qi in [:allQuotes.size] do
          if !covered[qi]! then
            let q := allQuotes[qi]!
            if q.startIdx >= loSame && q.endIdx <= c.startIdx then
              matchedIdxs := matchedIdxs.push qi
        -- Cross-sentence trailing standalone citation: e.g. `Heath writes "...". (Heath, vol. 1, p. 242).`
        if matchedIdxs.isEmpty && sentStart > prevEnd then
          let lead := trimStr (String.ofList (cs.extract sentStart c.startIdx).toList)
          if lead.isEmpty then
            let probePos := if sentStart >= 2 then sentStart - 2 else 0
            let (prevSentStart, _) := sentenceBoundsAround cs probePos
            let loPrev := max prevEnd prevSentStart
            for qi in [:allQuotes.size] do
              if !covered[qi]! then
                let q := allQuotes[qi]!
                if q.startIdx >= loPrev && q.endIdx <= sentStart then
                  matchedIdxs := matchedIdxs.push qi
        -- Support pre-citation in the same sentence: "Heath (vol. 1, p. 242) writes: \"...\""
        if matchedIdxs.isEmpty then
          let nextStart := if cIdx + 1 < cites.size then min sentEnd cites[cIdx + 1]!.startIdx else sentEnd
          if c.endIdx < nextStart then
            for qi in [:allQuotes.size] do
              if !covered[qi]! then
                let q := allQuotes[qi]!
                if q.startIdx >= c.endIdx && q.endIdx <= nextStart then
                  matchedIdxs := matchedIdxs.push qi
        for qi in matchedIdxs do
          covered := covered.set! qi true
          let q := allQuotes[qi]!
          out := out.push { rel, lineNo := b.lineNo, quoteText := q.text, vol := c.vol, pages := c.pages }
        -- Report any unsupported/unclosed quotation forms in this citation's sentence (or preceding sentence)
        let uLo := if matchedIdxs.isEmpty && sentStart > prevEnd && (trimStr (String.ofList (cs.extract sentStart c.startIdx).toList)).isEmpty then
            let probePos := if sentStart >= 2 then sentStart - 2 else 0
            max prevEnd (sentenceBoundsAround cs probePos).1
          else sentStart
        for uIdx in [:unsupported.size] do
          if !reportedUnsup.contains uIdx then
            let uq := unsupported[uIdx]!
            if uq.startIdx >= uLo && uq.startIdx < sentEnd then
              reportedUnsup := reportedUnsup.insert uIdx
              out := out.push {
                rel, lineNo := b.lineNo, quoteText := uq.text, vol := 0, pages := #[],
                uncheckedReason? := some "unsupported or unclosed Heath quotation form"
              }
        prevEnd := c.endIdx

      -- Account for every uncovered attributed quotation individually, even when another citation exists in the block
      for qi in [:allQuotes.size] do
        if !covered[qi]! then
          let q := allQuotes[qi]!
          let (sStart, sEnd) := sentenceBoundsAround cs q.startIdx
          let sentStr := String.ofList (cs.extract sStart sEnd).toList
          if (Base.Regex.search heathQuoteVerbRx (Base.str sentStr)).isSome then
            out := out.push {
              rel
              lineNo := b.lineNo
              quoteText := q.text
              vol := 0
              pages := #[]
              uncheckedReason? := some "Heath quotation without volume/page citation"
            }

      -- Account for any remaining unsupported/unclosed quotation attributed to Heath without a page citation
      for uIdx in [:unsupported.size] do
        if !reportedUnsup.contains uIdx then
          let uq := unsupported[uIdx]!
          let (sStart, sEnd) := sentenceBoundsAround cs uq.startIdx
          let sentStr := String.ofList (cs.extract sStart sEnd).toList
          if (Base.Regex.search heathQuoteVerbRx (Base.str sentStr)).isSome then
            reportedUnsup := reportedUnsup.insert uIdx
            out := out.push {
              rel, lineNo := b.lineNo, quoteText := uq.text, vol := 0, pages := #[],
              uncheckedReason? := some "unsupported or unclosed Heath quotation form"
            }
  return out

/-- The projection used only by R567. Typography and line-end hyphenation are
    owned by the shared Heath.tokens normaliser; E21 keeps its punctuation/case. -/
private def nonLatin (c : Char) : Bool :=
  let n := c.toNat
  !Heath.isLatinLetter c && ((0x370 <= n && n <= 0x52f) || (0x590 <= n && n <= 0x1fff) ||
    (0x2c00 <= n && n <= 0xd7ff) || (0xf900 <= n && n <= 0xfaff))

/-- Common independent words must never be interchanged by OCR alignment. In
    particular the less/lest family cannot spend the edit allowance. This guard
    also applies to insert/delete paths: quoted words cannot be deleted. -/
private def protectedWords : Array String :=
  ("a an the and or but nor not no yes if then than that this these those " ++
   "is are was were be been being can cannot could may might must shall should will would " ++
   "all any each every some none one two three four five first second third " ++
   "less lest least more most greater greatest equal equals unequal other another " ++
   "same different true false with without within from into onto upon on in at to " ++
   "of for by as so do does did have has had it its his her their our your they " ++
   "we he she them us only always never ever either neither both such much many " ++
   "before after above below between beyond over under out up down left right " ++
   "line lime lines point joint points angle angles triangle triangles square squares " ++
   "parallel perpendicular circle circles straight curved finite infinite " ++
   "possible impossible necessary sufficient positive negative added subtracted " ++
   "whole part parts farts common given made make take taken let set met meet " ++
   "form from latter later there their where when which who what whose why how").splitOn " " |>.toArray

/-- Review fix 01 (R567: a changed word is never passed). A protected word the OCR read
    (other than "a", which is also a figure letter) is what Heath printed: the alignment
    may not skip it, absorb it into a non-Latin run, merge it into a fragment, or, where
    the OCR shows no damage, replace it with a different word. A line end alone is not
    OCR damage for such a word. -/
private def guarded (p : String) : Bool :=
  let c := (p.replace "~" "").replace "≈" ""
  c.length > 1 && protectedWords.contains c

private def matchTokens (s : String) (ocr : Bool := false) : Array String := Id.run do
  let mut out : Array String := #[]
  let mut noisy := false
  let mut afterWord := false
  for t in Heath.tokens s ocr do
    if ocr && t == "\n" && afterWord && !out.isEmpty && out.back! != "§" then
      if !out.back!.startsWith "~" && !out.back!.startsWith "≈" then out := out.set! (out.size - 1) ("≈" ++ out.back!)
      afterWord := false
      continue
    if t.toList.any nonLatin then
      if out.back? != some "§" then out := out.push "§"
    else if t.toList.any (fun c => Heath.isLatinLetter c || c.isDigit) then
      let mixedCase := t.toList.drop 1 |>.any Char.isUpper
      if ocr && mixedCase && t.toLower != t && t.toUpper != t then noisy := true
      out := out.push ((if noisy then "~" else "") ++ t.toLower)
      noisy := false
      afterWord := true
      continue
    else if ocr && #["^", "£", "<", ">", "\\", "/", "«", "»", "&", "{", "}"].contains t then
      noisy := true
      if !out.isEmpty && out.back! != "§" && !out.back!.startsWith "~" then
        out := out.set! (out.size - 1) ("~" ++ out.back!.replace "≈" "")
    afterWord := false
  return out

/-- Fixed Book I spelling vocabulary, generated by evidence/Vocabulary.lean.
    It supplies word identities only; it carries no quotation, key or page grants.
    An unlisted token can match exactly; fuzzy spelling requires a listed word,
    a figure label, digits or a Roman numeral. --heath never changes this set. -/
private def latinVocabulary : Std.HashSet String :=
  Id.run do
    let mut words : Std.HashSet String := {}
    for w in "ab abc abcd abcf abd abdc abe abg abgd abh ability able abm about above abraham".splitOn " " do words := words.insert w
    for w in "abridgment abs absurd absurdity absurdum ac acb accordance according accordingly acd acdb ace acf achieve acprof".splitOn " " do words := words.insert w
    for w in "across actually acute acutely ad adapts adb adc add added adding addition additional adds ade adeb".splitOn " " do words := words.insert w
    for w in "adfe adjacent adjoining adjoins admiration admire admits advance advantage advised ae aeb aec aed aef aek".splitOn " " do words := words.insert w
    for w in "af afc affectionate afg after afterwards ag again against agb agh agk agreeing agrees ah ahc".splitOn " " do words := words.insert w
    for w in "ahead ahf ahk aigeias aigner aineias ak al alexandria algebra algebraic algebraical alike all allen allow".splitOn " " do words := words.insert w
    for w in "allowed allows alluding almost alone along alongside alpha alphabetical already also alter altered alternate although altitude".splitOn " " do words := words.insert w
    for w in "altogether always among an analysis ancient ancients and angle angled angles animated annotated another answer answered".splitOn " " do words := words.insert w
    for w in "answers anticlockwise any anyone anything anywhere apart apex apollonius apparently appeal appealing appear appearance appearing applicable".splitOn " " do words := words.insert w
    for w in "application applications applied applies apply applying appropriate arccos archimedes archive are area areas areparallel arg argue".splitOn " " do words := words.insert w
    for w in "argued argues arguing argument arguments aristotle arithmetic arm arming arms around arrangement arrangements arthur article articles".splitOn " " do words := words.insert w
    for w in "artmann arxiv as aside asino asinorum ask asks ass assent asserted assertions asses association assume assumed".splitOn " " do words := words.insert w
    for w in "assumes assuming assumption astronomers astronomy at attempt attempts attention attributes augustus author authority authors average avigad".splitOn " " do words := words.insert w
    for w in "avoiding away axes axiom axiomatics axioms axis az ba babylonian bac back bad bae bag balance".splitOn " " do words := words.insert w
    for w in "bar bart base bases basic basler bc bca bcd bce bcf bcg bd bdc bdec be".splitOn " " do words := words.insert w
    for w in "bear bears beauty bec because become becomes bed been befg before began begging begin beginner beginners".splitOn " " do words := words.insert w
    for w in "beginning begins behind being belongs below beman beneath benjamin benno bent bernhard beside best beta better".splitOn " " do words := words.insert w
    for w in "between betweenness betwixt beyond bf bfc bg bgh bh bha bhg bisect bisected bisection bisector bisects".splitOn " " do words := words.insert w
    for w in "bk bl blue bm boltyanskii bolyai bonola bonus book books both bottom boundaries boundary bounded bracket".splitOn " " do words := words.insert w
    for w in "bracketed brackets braden breadth breadthless breadths bridge bridges brief briefs bring brings brummelen build building builds".splitOn " " do words := words.insert w
    for w in "built but by bycontradiction byrne ca cab cae calc call called calling calls cambridge came camps".splitOn " " do words := words.insert w
    for w in "can cannot cantor capacities careful carl carried carries carroll carry carrying carslaw case cases cauchy cause".splitOn " " do words := words.insert w
    for w in "cb cba cbd cbe cbg cd cdb cde cdot ce cea cease ceb ced cef cent".splitOn " " do words := words.insert w
    for w in "centre centuries century certain certainly cf cfe cg cgb cgh ch chance change changed changing chapter".splitOn " " do words := words.insert w
    for w in "charge charles charleston charts chase cheated check checked checker chg ching choice choose chords chose chosen".splitOn " " do words := words.insert w
    for w in "chou christian chs circle circles circlesmeet circumference circumferences citation cite cites cities citing cl clairaut class".splitOn " " do words := words.insert w
    for w in "classic classical classrooms clause clay clean clear clearly clearness close closed closes closing clrm cluster code".splitOn " " do words := words.insert w
    for w in "coincide coincided coincidence coincides coinciding collected collection collections collects colours column com come comes comic commentary".splitOn " " do words := words.insert w
    for w in "commentators comments common commonly commonplace communistic companion companions company comparative compare compared compares comparison comparisons compass".splitOn " " do words := words.insert w
    for w in "compasses compelled compels complaint complement complements complete completes complex computation computer conceive conceived conception conceptions conchoid".splitOn " " do words := words.insert w
    for w in "conclude concluded concludes conclusion conclusions conclusively condemned condition conditionals conditions configuration confused congr congruence congruent conic".splitOn " " do words := words.insert w
    for w in "conjecture conjugation connecting consequence consequences consider considered considers constantly constituting construct constructed construction constructions constructs contain".splitOn " " do words := words.insert w
    for w in "contained containing contemporary content continuation continuity continuous continuously contra contradiction contradictions contrary contributes conventional convergence converse".splitOn " " do words := words.insert w
    for w in "converses convert converts convex convexoutline coordinate coordinates copied copies copy corner corners corollary corrected corresponding corresponds".splitOn " " do words := words.insert w
    for w in "cos cosine cosines cost cot could count counting countless countries counts courant course cousin cover covers".splitOn " " do words := words.insert w
    for w in "coxeter creation credited credits criteria criterion critic criticism cross crossbar crosses crossing crossings cs cslipublications cube".splitOn " " do words := words.insert w
    for w in "cum cuneiform curious curiously curves cut cuts cutting cx da dab dac dae daf danger daniel".splitOn " " do words := words.insert w
    for w in "date datum david day db dba dbc dbce dbcf dbe dc dca dcb dce dcf de".splitOn " " do words := words.insert w
    for w in "dea dean deb debate decidedly decides decisions declared decomposing deduction deductive def default defended defending defh".splitOn " " do words := words.insert w
    for w in "defined defines definition definitions deg degree deh deliberately delights demonstrandum demonstration denoting depend depends descartes describe".splitOn " " do words := words.insert w
    for w in "described describers describes describing description designating details determinant determined deviate df dfc dfe dfg dg dge".splitOn " " do words := words.insert w
    for w in "dgf dh dhg diagonal diagonals diagram diagrammatic diagrams dialogue diameter diameters did difference different difficult difficulties".splitOn " " do words := words.insert w
    for w in "difficulty digni dip direct direction directions directly discovered discoveries discovery disdain disjunctions displacements disposes disprove dissections".splitOn " " do words := words.insert w
    for w in "distance distances distinct distinctions distinctly distinguished divide divided divides dividing divisibility divisible division divisions djvelleman dkl".splitOn " " do words := words.insert w
    for w in "dl do docs dodgson does doi doing domain done dot double doubled doubles doubt doubts douglas".splitOn " " do words := words.insert w
    for w in "dover doverpublications down draw drawing drawn draws dress drew drop dropped duality dull during ea eab".splitOn " " do words := words.insert w
    for w in "each ead eaf earlier early earns earth easily easy eat eb eba ebc ebca ebcd ebcf".splitOn " " do words := words.insert w
    for w in "ebch ebd ebg ebooks ec ecd ecf eclipses ed edf edg edition editions editors edu edward".splitOn " " do words := words.insert w
    for w in "ef efd efg efgh eg egb egcf egf egyptian eh ehc eight eighty einstein either elegant".splitOn " " do words := words.insert w
    for w in "elementary elements eli elisha ellipse ellipses elliptic else elsewhere employed enables enclose encounters end endless ends".splitOn " " do words := words.insert w
    for w in "english enough enter enthusiasm entirely entitled enunciation epicureans eq equal equalities equality equally equals equation equations".splitOn " " do words := words.insert w
    for w in "equator equidecomposable equilateral equivalent erat eric erlangen erroneous erycinus essay essence essent establishing etc eucl euclid".splitOn " " do words := words.insert w
    for w in "euclidean eudemus eugene even evenly ever every everything evidence evident evidently exact exactly example exceeding exceeds".splitOn " " do words := words.insert w
    for w in "except exchanged exchanges exchanging exclaimed excludes exist existence exists expected explained explains explanation exploring exposition expressed".splitOn " " do words := words.insert w
    for w in "expresses expressing expression expressions extend extent exterior extremities extremity fa fabric face fachgebiete faciendum facsimile fact".splitOn " " do words := words.insert w
    for w in "facts fag failed fails fall fallen falling falls false famous fan fancy far farther fast fastened".splitOn " " do words := words.insert w
    for w in "faulty fb fba fbc fc fce fd fdc fde fe fec fecg fed feet felix fellow".splitOn " " do words := words.insert w
    for w in "felt ferdinand few fewer fg fh field fields fifth figure figures file files fill fills final".splitOn " " do words := words.insert w
    for w in "find finding finds finished finishes finite finitely first fit fits fitted five fix fixed fixes fk".splitOn " " do words := words.insert w
    for w in "fkh fkm fl fm foci fodder foenum fold follow following follows foot footer for forbids force".splitOn " " do words := words.insert w
    for w in "fore form formal formalization formalizing formed former forming formula fortiori forty found foundations founded four fourth".splitOn " " do words := words.insert w
    for w in "frac fraction fragment frederickson free freedom freek french friedrich friendly from full fulltext fun functions fundamental".splitOn " " do words := words.insert w
    for w in "further future ga gamma gao gap gathered gathers gauss gave gb gbc gbca gbe gc gcb".splitOn " " do words := words.insert w
    for w in "ge gef geminus general generalises generally generations generous genius genuineness geometer geometers geometric geometrical geometries geometry".splitOn " " do words := words.insert w
    for w in "geometryunbound george gert gets gf gfe gh ghd ghf ghm girolamo github give given gives giving".splitOn " " do words := words.insert w
    for w in "gk gkd gkl gl glance glen glenn gm gnf gnomon go goes going good gov grand".splitOn " " do words := words.insert w
    for w in "grant granted grants great greater greek greenberg greg ground group groups grown grows gt guess guesses".splitOn " " do words := words.insert w
    for w in "guide gutenberg ha habit had hahn half halfturns halve halved halves halving hand hands hangs happens".splitOn " " do words := words.insert w
    for w in "hard hardcover harder hardest hartshorne has haskell have having hay hb hc he head heading heads".splitOn " " do words := words.insert w
    for w in "heart heath heavenly heavens heiberg height heinrich held help hence henry herbert here heron hexagons hf".splitOn " " do words := words.insert w
    for w in "hfe hg hgf hgfe hgl hides hierapolis higher hilbert him himself hinged hingeing hipparchus hippias his".splitOn " " do words := words.insert w
    for w in "historical historiography history hk hkf hlkf hm hold holds hole holes homes honour honours horizon horn".splitOn " " do words := words.insert w
    for w in "how however html htpiwl https hyperbola hyperbolic hypotheses hypothesis ian idea if iff ignorant ii iii".splitOn " " do words := words.insert w
    for w in "ill illinois image images imaginary imagined immediately impatient implications implies imply impossibility impossible impressive in inaccurate".splitOn " " do words := words.insert w
    for w in "incidence inclination include included incommensurable inconclusive inconsistent inconvenient incorporating increase increased indefinitely indemonstrable independence independent indicate".splitOn " " do words := words.insert w
    for w in "indifferent indirect indivisible indivisibles ineq inequality infer inference inferred infers infinite ingenuity inline inner innovations inserted".splitOn " " do words := words.insert w
    for w in "inserts inside insidecircle insists instead instructive intelligible interactive interesting interior internet interpolated interpolation interpolator interpreting intersection".splitOn " " do words := words.insert w
    for w in "intersections interstices intervals into introduction investigate investigated investigating investigation invoke involved involving inward inwards io ipsi".splitOn " " do words := words.insert w
    for w in "irrefl irrefragable is isaac isosceles issuing it its itself iv iy jacques jala jay jens jeremy".splitOn " " do words := words.insert w
    for w in "jibe jing john join joined joining joins journal judges judging judgment just justify kc kd kedlaya".splitOn " " do words := words.insert w
    for w in "keep keeping keeps kenneth kept kf kfc kfg kflm kg kgc kh khg killing kin kind".splitOn " " do words := words.insert w
    for w in "kinder kiran kite kl klein klh km knew know knowledge known knows kong kskedlaya labour lafantasie".splitOn " " do words := words.insert w
    for w in "laid land lands lang lardner large larger last later latham law lay laying lays lb le".splitOn " " do words := words.insert w
    for w in "leading leaf leafs lean leaneuclid leans learn learner learnt least leave leaves leaving lectures led left".splitOn " " do words := words.insert w
    for w in "lemma lemmas len length lengths leonardo less lesson lessons let lets letter letters level lewis liang".splitOn " " do words := words.insert w
    for w in "liar lib library lie lies life like likely likewise limitation limits lincoln lindemann line linear lined".splitOn " " do words := words.insert w
    for w in "lines link links list listed listen lists literally little lively lkh lobachevsky logic logical long longer".splitOn " " do words := words.insert w
    for w in "longest look looked looking looks loomis lost love loved lt lucid lying lyman maa machine macmillanlearning".splitOn " " do words := words.insert w
    for w in "made magnitude magnitudes main make makes making man manders manifest manifesto manner manuscripts many maor mapsto".splitOn " " do words := words.insert w
    for w in "marcia marked marking marks martin marvel marvin master math mathbf mathematician mathematicians mathematics mathematik mathrm matter".splitOn " " do words := words.insert w
    for w in "may md me mean meaning means meanwhile measure measured measuring meet meeting meets members menelaus mentioned".splitOn " " do words := words.insert w
    for w in "mere merely met method methods metric mhg michael middle might miller mirror mishnah miss missed missing".splitOn " " do words := words.insert w
    for w in "mixed ml modern moment more moreover morgan moritz morrow most motion motions moura mouse moved moves".splitOn " " do words := words.insert w
    for w in "moving mpg mprl ms mss much mueller multilateral multiple multiples multiplication multiply multiplying mumma muse must".splitOn " " do words := words.insert w
    for w in "my nahin nail name named namely names naming nathaniel nearer neat necessary necessity need needed needham".splitOn " " do words := words.insert w
    for w in "needs negations negative neighbouring neither nelsen neq net neutral never new next nicholas nicomedes nikolai nl".splitOn " " do words := words.insert w
    for w in "no non none nor not note notes nothing noting notion notions notwithstanding november now nowhere number".splitOn " " do words := words.insert w
    for w in "numbers object objection objectionable objections objector objects oblique oblong observation observe observed observes observing obtuse obvious".splitOn " " do words := words.insert w
    for w in "obviously occur october odd oenopides of off offer offers official often old older oliver olympiad omission".splitOn " " do words := words.insert w
    for w in "omits on once one ones online only onray onto open opening openlibrary opens opposite oppositesidesof or".splitOn " " do words := words.insert w
    for w in "order orders ordinary org origin original oso other others otherwise ought our ours out outline outside".splitOn " " do words := words.insert w
    for w in "outward over overlap overlapping overrightarrow overruns owe own ox page pages pair pairs paper paperback papers".splitOn " " do words := words.insert w
    for w in "pappus papyri papyrus parabola paradoxes paradoxical parallel parallelism parallelogram parallelogrammic parallelograms parallels parentheses parenthesis part partial".splitOn " " do words := words.insert w
    for w in "particular parts pasch pass passage passages passes past paste pasting patient paul pays pdf peletier people".splitOn " " do words := words.insert w
    for w in "perceive perception perimeter perimeters periphery perpendicular perpendiculars petitio pfleiderer philo philosophy phraseology phrasing pi picking picks".splitOn " " do words := words.insert w
    for w in "picture pictures piece pieced pieces pierre pillars place placed placement places plain plainly plan plane playfair".splitOn " " do words := words.insert w
    for w in "playful plays plumb pm point pointed pointer pointing points pole polybius polygons polyhedra pons porism porphyry".splitOn " " do words := words.insert w
    for w in "position positions positive possibility possible post postpone postponed postulate postulated postulates potts power pp practical practically".splitOn " " do words := words.insert w
    for w in "practice praise pre preceded preceding prefers preliminary premising present preserves press presumably presumes prime princeton principii".splitOn " " do words := words.insert w
    for w in "principle print printed printing prints probable probably problem problems proceeded proclus produce produced produces producing product".splitOn " " do words := words.insert w
    for w in "products programme projective proleptic promised proof proofs prop properly proportions proposed proposition propositions prove proved proves".splitOn " " do words := words.insert w
    for w in "provides proving psellus ptolemy public published pubs purdue purely purpose put puts putting pyramid pythagoras pythagorean".splitOn " " do words := words.insert w
    for w in "pythagoreans quadarea quadratrix quadratures quadrilateral quadrilaterals quaesitum qualification quarter question qui quick quietly quite quod quotations".splitOn " " do words := words.insert w
    for w in "quote quoted quotes quotients radians radii radius rainbow random rare rather ratio rational ratios ray rays".splitOn " " do words := words.insert w
    for w in "re reach reached reaches read readable reader readers reading reads real really rearrangement rearranging reason reasoned".splitOn " " do words := words.insert w
    for w in "reasoning rebuild rebuilding rebuilds rebuilt recalls recast recent recipe reckoned recognise recognised reconstruction recount rectangle rectangles".splitOn " " do words := words.insert w
    for w in "rectilineal recut red reductio reduction refer reference references referring refers reflection reflections refute refuted refutes refuting".splitOn " " do words := words.insert w
    for w in "regard regarding regards region regular reissue rejects related relation relative reluctance rely remade remain remainder remainders".splitOn " " do words := words.insert w
    for w in "remaining remains remark remarks remember rendering repeats replied replies reply reports represent representation representing reprint require".splitOn " " do words := words.insert w
    for w in "required requires requiring researches resolved resort respect respectively rest restates restriction rests result return returns review".splitOn " " do words := words.insert w
    for w in "revised rfl rgn rhomboid rhombus richard richeson ridicule riemann right rigid rises rivals robbins robert roberto".splitOn " " do words := words.insert w
    for w in "robin rods roger room root roots rougeux round route roy ru rule ruler rules run running".splitOn " " do words := words.insert w
    for w in "runs saccheri sacrificed safe safer said sake same samebase samesideof sanderson satisfaction satisfy satisfying savile saw".splitOn " " do words := words.insert w
    for w in "say saying says scalene scan scant scholarly scholium school schoolchildren schopenhauer schubring schumacher schwarz science scientific".splitOn " " do words := words.insert w
    for w in "scope scott scribes se sea sebastian second section sections see seeing seem seems seen sees segment".splitOn " " do words := words.insert w
    for w in "seldom selected self semicircle sense sentence sentences separate separately separates separating separation september series serve serves".splitOn " " do words := words.insert w
    for w in "set sets setting settle settles several shall shan shang shape share shared shields shin ship ships".splitOn " " do words := words.insert w
    for w in "shoelace shore short shorter shortfall should show showed showing shown shows shtml shuts side sided sides".splitOn " " do words := words.insert w
    for w in "sign signed silent similar similarly simpler simplicity simplifies simply simson sin since sine single sir site".splitOn " " do words := words.insert w
    for w in "sites situated six sixth size sketches slides sliding slight slightly slim slip slipped slopes small smaller".splitOn " " do words := words.insert w
    for w in "smith so societies solids solution solved solving some someone something somewhere soonho sophisms sort sorts sought".splitOn " " do words := words.insert w
    for w in "source space spaces spares speak speaking speaks special specific spells sphere spherical spiral splits spoken springer".splitOn " " do words := words.insert w
    for w in "sq sqrt square squared squares squaring staff stage stand standing standpoint stands stanford start starting starts".splitOn " " do words := words.insert w
    for w in "state stated statement statements states statistik stay stays steele step stephen steps sterner stewart stick still".splitOn " " do words := words.insert w
    for w in "stillwell stock stones stop stops store stories story straight straightedge stresses stretch stretching strictures strike stroke".splitOn " " do words := words.insert w
    for w in "struck structure student students studies subject substitution subtend subtended subtending subtends subtracted subtraction succeed success successive".splitOn " " do words := words.insert w
    for w in "successively such sufficient suggested suit suitable sum sums sundial superposition supplied supplies supply supports suppose supposed".splitOn " " do words := words.insert w
    for w in "supposes supposing supposition surface surprisingly surveyor suspects swap symmetry system systems table tables tablets tacit tacitly".splitOn " " do words := words.insert w
    for w in "tactic take taken takes taking tale tales tangents tannery taught teachers teaches techniques tells term terminated".splitOn " " do words := words.insert w
    for w in "terms tests text textbook textbooks tfrac thales than thanks that the their theirs them theme themselves".splitOn " " do words := words.insert w
    for w in "then theon theorem theorems theoretical theory there therefore these theta they thibaut thing things thinks thinspace".splitOn " " do words := words.insert w
    for w in "third thirteen thirty this thomas those though thought three threshold through throughout thus till time times".splitOn " " do words := words.insert w
    for w in "to today todhunter together told too took top topics touch touching tour towards tower townsend trace".splitOn " " do words := words.insert w
    for w in "traces track traditional trans transcendental transcribed transformation transformations translated translation translations translators transversal trap trapezia trapezium".splitOn " " do words := words.insert w
    for w in "travel treatise treats trial triangle triangles trichotomy tried trigonometric trigonometry trilateral trisect trisection tristan true truly".splitOn " " do words := words.insert w
    for w in "trumbull trusted truth try turn turned turning turns twelve twentieth twenty twice two typical ullrich umich".splitOn " " do words := words.insert w
    for w in "unbound unchecked und under underlies understand understood undertake unequal unequals uninstructed unique uniqueness unit universally unless".splitOn " " do words := words.insert w
    for w in "unnecessarily unnecessary unsaid unsatisfactory until unwillingly up upon upright upwards us use used useful user uses".splitOn " " do words := words.insert w
    for w in "using usual vague validity valuable van varepsilon vch vector vectors velleman verb veritable vertex vertical vertically".splitOn " " do words := words.insert w
    for w in "vertices very vi view virtue visit visual vitruvius vividly vol volume von wait waits walk walks".splitOn " " do words := words.insert w
    for w in "want wanted wanting wants wantzel wardhaugh warning warns was way ways we web weighing weighs well".splitOn " " do words := words.insert w
    for w in "were what whatever when whence whenever where whereas wherever whether which whichever while who whoever whole".splitOn " " do words := words.insert w
    for w in "wholes whom whose why wiedijk wiley wilhelm will windfall windmill wise wish with within without woodruff".splitOn " " do words := words.insert w
    for w in "wooster word wording words work worked workings works worth would write writer writes writing written www".splitOn " " do words := words.insert w
    for w in "xenocrates xiao yaglom year yellow yes yet you your zeno zero zhang zhong ziegler".splitOn " " do words := words.insert w
    return words

private def charDistance (a b : String) : Nat := Id.run do
  let aa := a.toList.toArray
  let bb := b.toList.toArray
  if aa.size > 64 || bb.size > 64 then return 65
  let mut prev := Array.range (bb.size + 1)
  for i in [:aa.size] do
    let mut row := #[i + 1]
    for j in [:bb.size] do
      row := row.push (min (prev[j + 1]! + 1)
        (min (row[j]! + 1) (prev[j]! + if aa[i]! == bb[j]! then 0 else 1)))
    prev := row
  return prev.back!

private def romanTokens : Array String := #["i", "ii", "iii", "iv", "v", "vi", "vii", "viii", "ix", "x", "xi", "xii",
  "xiii", "xiv", "xv", "xvi", "xvii", "xviii", "xix", "xx"]

/-- Character distance additionally recognises common OCR glyph fusions. This
    is an edit-cost feature, never an E21 transcription equivalence. -/
private def ocrDistance (a b : String) : Nat :=
  let shapes := fun (s : String) =>
    s.replace "cl" "d" |>.replace "rn" "m" |>.replace "in" "m" |>.replace "ii" "u"
  min (charDistance a b) (charDistance (shapes a) (shapes b))

/-- OCR damage evidence: a damaged glyph ("~"), or a line end ("≈") on a token that is
    not itself a listed word. A listed word at a line end is a clean reading. -/
private def noiseOf (p : String) : Bool :=
  let c := (p.replace "~" "").replace "≈" ""
  p.startsWith "~" || (p.startsWith "≈" && !(latinVocabulary.contains c || protectedWords.contains c))

private def tokenCost (q p : String) (contextTokens : Nat := 0) : Nat :=
  let glyph := p.startsWith "~"
  let lineEnd := p.startsWith "≈"
  let p := if glyph || lineEnd then String.ofList (p.toList.drop 1) else p
  -- A listed word at a line end is a clean reading, except that the line may have cut its tail.
  let noisy := glyph || (lineEnd && (!(latinVocabulary.contains p || protectedWords.contains p) ||
    q.startsWith p || p.startsWith q))
  if q == p then 0
  else if !noisy && guarded p && q.length > 1 && !q.toList.all Char.isDigit && !romanTokens.contains q then 10000
  else if contextTokens < 12 && p.length * 2 < q.length then 10000
  else if !(latinVocabulary.contains q || protectedWords.contains q || q.length == 1 ||
      q.toList.all Char.isDigit || romanTokens.contains q) then 10000
  else if romanTokens.contains q && charDistance q p <= 2 then 1
  else if protectedWords.contains q && protectedWords.contains p &&
      (!noisy || charDistance q p <= 2) then 10000
  else if latinVocabulary.contains q && latinVocabulary.contains p &&
      (!noisy || (charDistance q p <= 2 && !q.startsWith p && !p.startsWith q)) then 10000
  else if noisy && (contextTokens >= 12 ||
      charDistance q p <= max 2 ((2 * max q.length p.length + 2) / 3)) then 1
  else if !noisy && ocrDistance q p <= max 2
      (if contextTokens >= 12 then (max q.length p.length + 1) / 2 else (max q.length p.length + 2) / 3) then 1
  else 10000

/-- Strip only a recognisable running head at the beginning of a cited page.
    No internal body text, uncited page, or arbitrary gap is dropped. -/
private def pageBodyText (text : String) : String := Id.run do
  let ls := (text.splitOn "\n").toArray
  let mut start := 0
  let mut sawHead := false
  for i in [:min 8 ls.size] do
    let raw := trimStr ls[i]!
    let t := raw.toUpper
    let headerTokens := Heath.tokens raw
    let header := raw == t && containsSub t "PROPOSITION" &&
      headerTokens.all (fun tok => tok == "PROPOSITION" || tok == "PROPOSITIONS" ||
        tok.toList.all (fun c => c.isDigit || ".,;:[]()-IVXLC".contains c))
    if header || t == "BOOK I" then
      sawHead := true
      start := i + 1
    else if sawHead then
      let cs := t.toList
      if t.isEmpty || (raw.startsWith "[" && raw.length <= 50) ||
          cs.all (fun c => c.isDigit || c.isWhitespace || c == 'I' || c == '[' || c == ']') then
        start := i + 1
      else break
  return String.intercalate "\n" (ls.extract start ls.size).toList

/-- At most ceil(n/4), capped at twelve token edits for the entire
    quotation (including every ellipsis segment). Single Latin-token quotations
    require exact tokens. Non-Latin runs consume at most twelve OCR tokens.
    Quoted Latin words cannot be deleted; only a lost single-letter figure label
    may be deleted. OCR fragments can be joined, and lost spaces can be restored.
    The finite matrix is at most 513 × 16385 cells. -/
def quoteMatchesPageText (quoteText pageText : String) : Bool := Id.run do
  let mut qs : Array String := #[]
  for seg in splitQuoteSegments quoteText do
    let ts := matchTokens seg
    if ts.isEmpty then return false
    if !qs.isEmpty then qs := qs.push "…"
    qs := qs ++ ts
  let ps := matchTokens pageText true
  let n := (qs.filter fun s => s != "§" && s != "…").size
  if qs.isEmpty || ps.isEmpty || qs.size > 512 || ps.size > 16384 then return false
  let budget := if n <= 1 then 0 else min 12 ((n + 3) / 4)
  let inf := 10000
  -- Free start and end select a contiguous span; ellipses alone permit gaps.
  let mut rows : Array (Array Nat) := #[Array.replicate (ps.size + 1) 0]
  for i in [:qs.size] do
    let q := qs[i]!
    let prev := rows.back!
    let mut row := Array.replicate (ps.size + 1) inf
    if q == "…" then
      row := row.set! 0 prev[0]!
      for j in [:ps.size] do row := row.set! (j + 1) (min prev[j + 1]! row[j]!)
    else if q == "§" then
      for j in [:ps.size + 1] do
        let mut best := prev[j]!
        for k in [1:min 12 j + 1] do
          if guarded ps[j - k]! then break
          best := min best prev[j - k]!
        row := row.set! j best
    else
      let deletion := if q.length == 1 && q.toList.all Char.isAlpha then 1 else inf
      row := row.set! 0 (prev[0]! + deletion)
      for j in [:ps.size] do
        let p := ps[j]!
        let sub := if prev[j]! <= budget then prev[j]! + tokenCost q p n else inf
        let mut best := min sub
          (min (row[j]! + if guarded p then inf else 1) (prev[j + 1]! + deletion))
        -- Punctuation damage can split a single OCR word into short fragments.
        for k in [2:min 3 (j + 1) + 1] do
          let frags := ps.extract (j + 1 - k) (j + 1)
          let cleanFrags := frags.map fun s => (s.replace "~" "").replace "≈" ""
          if prev[j + 1 - k]! <= budget && cleanFrags.all (fun s => s.length <= 8 && s != "§") &&
              !(cleanFrags.any (fun s => guarded s && s != q)) then
            let merged := (if frags.any (fun s => s.startsWith "~" || s.startsWith "≈") then "~" else "") ++ String.join cleanFrags.toList
            best := min best (prev[j + 1 - k]! + max 1 (tokenCost q merged n))
        -- A lost space or compound hyphen may fuse two adjacent quoted tokens.
        if i > 0 && qs[i - 1]! != "§" && qs[i - 1]! != "…" && rows[i - 1]![j]! <= budget then
          let joined := qs[i - 1]! ++ q
          let cleanP := (p.replace "~" "").replace "≈" ""
          if joined == cleanP then best := min best (rows[i - 1]![j]! + 1)
          else if guarded p then pure ()
          else if (q.length == 1 || qs[i - 1]!.length == 1) && charDistance joined cleanP <= 1 then
            best := min best (rows[i - 1]![j]! + 1)
          else if (cleanP.toList.any Char.isDigit || noiseOf p) && charDistance joined cleanP <= 2 then
            best := min best (rows[i - 1]![j]! + 2)
          else if noiseOf p && latinVocabulary.contains q && latinVocabulary.contains qs[i - 1]! &&
              charDistance joined cleanP <= (max joined.length cleanP.length + 1) / 2 then
            best := min best (rows[i - 1]![j]! + 2)
        row := row.set! (j + 1) best
    rows := rows.push row
  return rows.back!.any (· <= budget)

def exceptionHeader : String := "key\tunit\tpage\tquoted\tstore_text\tverdict\treviewed_by"

private structure ReviewedRow where
  key : String
  unit : String
  page : Nat
  quoted : String
  deriving Inhabited

private def exceptionAnchor : String := "heath/E15-EXCEPTIONS.tsv"

/-- Optional table: absence grants nothing. A supplied table is strictly parsed,
    never partially used. Header-only, truncated and duplicate tables are red. -/
private def parseExceptions (text : String) : Except String (Array ReviewedRow) := do
  if !text.endsWith "\n" then throw "unterminated review table (possible truncation)"
  let mut ls := ((text.replace "\r\n" "\n").splitOn "\n").toArray
  if ls.back? == some "" then ls := ls.pop
  if ls.size < 2 || ls[0]! != exceptionHeader then throw "missing header or reviewed rows"
  if ls.size > 1025 then throw "more than 1024 reviewed rows"
  let mut rows : Array ReviewedRow := #[]
  let mut seen : Std.HashSet String := {}
  for line in ls.extract 1 ls.size do
    let cs := (line.splitOn "\t").toArray
    if cs.size != 7 || cs.any (fun s => s.toList.all Heath.isSpace || s != trimStr s) then
      throw "expected seven nonempty, unpadded fields per reviewed row"
    if !cs[5]!.startsWith "OCR error: " || (cs[5]!.toList.drop 11).all Heath.isSpace then
      throw "reviewed verdict must state an OCR error and its reason"
    let some page := cs[2]!.toNat? | throw "invalid reviewed page"
    if page == 0 || page > 9999 || !isUnitId cs[1]! then throw "invalid reviewed unit or page"
    let ks := (cs[0]!.splitOn ":").toArray
    if ks.size != 4 || ks[0]! != "not_found" || ks[2]! != s!"v1p{page}" then
      throw "reviewed key must name its exact volume 1 page"
    let unitNum := ((cs[1]!.splitOn ".").getLast!).toNat?.getD 0
    if unitNum == 0 || unitNum > 48 ||
        !(#[s!"mishnah/I/{pad2 unitNum}.md", s!"reading/I/{pad2 unitNum}.md"].contains ks[1]!) then
      throw "reviewed key and unit differ"
    if ks[3]!.length != 12 || !(ks[3]!.toList.all fun c => c.isDigit || ('a' <= c && c <= 'f')) then
      throw "invalid legacy quotation hash"
    if seen.contains cs[0]! then throw "duplicate reviewed key"
    seen := seen.insert cs[0]!
    rows := rows.push { key := cs[0]!, unit := cs[1]!, page, quoted := cs[3]! }
  return rows

private def readExceptions (inp : CoreIn) : IO (Except Finding (Array ReviewedRow)) := do
  let some dir := inp.heath.dir? | return .ok #[]
  let path := dir / "E15-EXCEPTIONS.tsv"
  try
    let md ← path.symlinkMetadata
    if md.type != .file then return .error (inputUnreadable exceptionAnchor "review table is not a regular file")
    if md.byteSize > 2097152 then return .error (inputMalformed exceptionAnchor "review table exceeds 2 MiB")
    let bytes ← IO.FS.withFile path .read fun h => h.read 2097153
    if bytes.size != md.byteSize.toNat then return .error (inputUnreadable exceptionAnchor "short or changed review-table read")
    let some txt := String.fromUTF8? bytes | return .error (inputUnreadable exceptionAnchor "invalid UTF-8 review table")
    if (trimStr txt).isEmpty then return .error (inputEmpty exceptionAnchor "empty review table")
    if txt.contains '\u0000' then return .error (inputMalformed exceptionAnchor "NUL in review table")
    match parseExceptions txt with
    | .error e => return .error (inputMalformed exceptionAnchor e)
    | .ok rows => return .ok rows
  catch e =>
    match e with
    | .noFileOrDirectory .. => return .ok #[]
    | _ => return .error (inputUnreadable exceptionAnchor "cannot read review table")

private def quotationKey (q : HeathQuotation) : String :=
  s!"not_found:{q.rel}:v{q.vol}p{q.pages.getD 0 0}:{quoteStableHash q.quoteText}"

private def rowMatches (r : ReviewedRow) (u : BookIUnit) (q : HeathQuotation) : Bool :=
  r.unit == u.short && q.uncheckedReason?.isNone && q.vol == 1 && q.pages == #[r.page] &&
  r.key == quotationKey q && Heath.tokens r.quoted == Heath.tokens q.quoteText

/-- Bounded reads refuse symlinks at any component below root, devices, invalid UTF-8, NULs and empty
    files before parsing. Metadata/read-size agreement catches partial or changed reads. -/
private def readTextUnder (root : System.FilePath) (rel anchor : String) : IO (Except Finding String) := do
  if rel.isEmpty || (System.FilePath.mk rel).isAbsolute || rel.contains '\\' || rel.contains '\x00' ||
      (rel.splitOn "/").any (fun s => s.isEmpty || s == "." || s == "..") then
    return .error (inputUnreadable anchor s!"noncanonical path {anchor}")
  try
    let mut path ← IO.FS.realPath root
    if (← path.symlinkMetadata).type != .dir then
      return .error (inputUnreadable anchor s!"not a directory root for {anchor}")
    let parts := (rel.splitOn "/").toArray
    for i in [:parts.size] do
      path := path / parts[i]!
      let cm ← path.symlinkMetadata
      if cm.type == .symlink || (i + 1 < parts.size && cm.type != .dir) ||
          (i + 1 == parts.size && cm.type != .file) then
        return .error (inputUnreadable anchor "symlink or non-regular text input")
    let md ← path.symlinkMetadata
    if md.type != .file then return .error (inputUnreadable anchor "not a regular text file")
    if md.byteSize > 2097152 then return .error (inputMalformed anchor "text exceeds 2 MiB")
    let bytes ← IO.FS.withFile path .read fun h => h.read 2097153
    if bytes.size != md.byteSize.toNat then return .error (inputUnreadable anchor "short or changed text read")
    let some txt := String.fromUTF8? bytes | return .error (inputUnreadable anchor "invalid UTF-8 text")
    if txt.contains '\u0000' then return .error (inputMalformed anchor "NUL in text")
    if (trimStr txt).isEmpty then return .error (inputEmpty anchor "empty text")
    return .ok txt
  catch e =>
    match e with
    | .noFileOrDirectory .. => return .error (inputMissing anchor s!"missing {anchor}")
    | _ => return .error (inputUnreadable anchor s!"cannot read {anchor}")

private def readPage (store : HeathTextStore) (vol pg : Nat) : IO (Except Finding (Option String)) := do
  let some dir := store.dir? | return .ok none
  let anchor := s!"heath/vol{vol}/p{pad3 pg}.txt"
  let candidates := #[s!"vol{vol}/p{pad3 pg}.txt", s!"vol{vol}/p{pg}.txt"]
  for rel in candidates do
    match ← readTextUnder dir rel anchor with
    | .ok txt => return .ok (some txt)
    | .error f => if !f.key.startsWith "input_missing:" then return .error f
  -- Preserve the frozen store's supported DjVu fallback and missing-page keys.
  if (vol == 1 && store.hasXml1) || (vol == 2 && store.hasXml2) then
    return .ok (← readHeathPageText? store vol pg)
  return .ok none

/-- The pure core: unit `u`'s commentary quotations against the page text of the `--heath` store. -/
def core (inp : CoreIn) (u : BookIUnit) : IO CoreOut := do
  let nn := pad2 u.num
  let defaultRels := #[s!"mishnah/I/{nn}.md", s!"reading/I/{nn}.md"]
  let mut commRels := (inp.nodeFiles.getD s!"commentary:{u.short}" defaultRels).filter (·.endsWith ".md")
  if commRels.isEmpty then commRels := defaultRels
  let mut inputFs : Array Finding := #[]
  let mut fs : Array Finding := #[]
  let mut allQuots : Array HeathQuotation := #[]
  for rel in commRels do
    match ← readTextUnder inp.tree rel rel with
    | .error f => inputFs := inputFs.push f
    | .ok txt => allQuots := allQuots ++ extractFileQuotations rel txt

  -- delta 1: the store must hold page text whenever a quotation needs a page
  if allQuots.any (fun q => q.uncheckedReason?.isNone && !q.pages.isEmpty) then
    match inp.heath.dir? with
    | none =>
      inputFs := inputFs.push (inputMissing "--heath"
        "no Heath page-text store given (pass --heath DIR holding vol<N>/p<NNN>.txt)")
    | some d =>
      if !(← heathStoreHasText inp.heath) then
        inputFs := inputFs.push (inputEmpty "--heath"
          s!"--heath {d} holds no page text (vol<N>/p<NNN>.txt) and no DjVu XML; page images are not a text store")

  let rows ← match ← readExceptions inp with
    | .ok rs => pure rs
    | .error f => inputFs := inputFs.push f; pure #[]
  for row in rows do
    if (row.unit == u.short && !(allQuots.any (rowMatches row u))) ||
        (u.short == inp.units[0]!.short && !(inp.units.any (·.short == row.unit))) then
      fs := fs.push {
        key := mkKey "stale_exception" [exceptionAnchor, (row.key.splitOn ":").getD 1 "",
          s!"v1p{row.page}", hashAnchor (String.intercalate " " (Heath.tokens row.quoted).toList)]
        msg := s!"reviewed row {row.key} has no identical quotation, unit and page in the commentary"
      }

  for q in allQuots do
    let qh := if !q.quoteText.isEmpty then quoteStableHash q.quoteText
              else quoteStableHash (q.uncheckedReason?.getD "unchecked")
    if let some reason := q.uncheckedReason? then
      let qClip := if q.quoteText.isEmpty then "" else s!" \"{clipStr q.quoteText 48}\""
      fs := fs.push {
        key := s!"unchecked:{q.rel}:{qh}"
        msg := s!"unchecked: {q.rel}:{q.lineNo} ({reason}){qClip}"
      }
      continue
    let mut texts : Array String := #[]
    let mut missingPage? : Option Nat := none
    for pg in q.pages do
      match ← readPage inp.heath q.vol pg with
      | .ok (some pt) =>
        if (trimStr pt).isEmpty || pt.utf8ByteSize > 2097152 || pt.contains '\u0000' then
          inputFs := inputFs.push (inputMalformed s!"heath/vol{q.vol}/p{pad3 pg}.txt" "empty, oversized or malformed cited page")
          if missingPage?.isNone then missingPage? := some pg
        else texts := texts.push (pageBodyText pt)
      | .error f =>
        inputFs := inputFs.push f
        if missingPage?.isNone then missingPage? := some pg
      | .ok none =>
        if missingPage?.isNone then missingPage? := some pg
    if let some mp := missingPage? then
      fs := fs.push {
        key := s!"unchecked:{q.rel}:v{q.vol}p{mp}:{qh}"
        msg := s!"unchecked: {q.rel}:{q.lineNo} (vol. {q.vol}, p. {mp}) \"{clipStr q.quoteText 48}\""
      }
    else if q.pages.isEmpty then
      fs := fs.push {
        key := s!"unchecked:{q.rel}:{qh}"
        msg := s!"unchecked: {q.rel}:{q.lineNo} (no resolved Heath pages)"
      }
    else
      let combined := String.intercalate " " texts.toList
      if !(rows.any (fun r => rowMatches r u q)) && !quoteMatchesPageText q.quoteText combined then
        let p0 := q.pages.getD 0 0
        fs := fs.push {
          key := s!"not_found:{q.rel}:v{q.vol}p{p0}:{qh}"
          msg := s!"quotation not found: {q.rel}:{q.lineNo} (vol. {q.vol}, p. {p0}) \"{clipStr q.quoteText 48}\""
        }
  return CoreOut.ofFindings (inputFs ++ fs)

/-- E15's metadata: the source of its `[[control]]` and `[[edge]]` tables. -/
def control : Control := {
  id := "E15"
  family := "edition"
  scope := "unit"
  control := "Commentary quotations found on the Heath page they cite"
  redWhen := "a quote not found"
  upstream := "heath pages"
  release := "all"
  note := "Tier file: bounded OCR token alignment on cited pages; reviewed key-bound rows in --heath/E15-EXCEPTIONS.tsv; unusable inputs are red"
  edges := #[{
    id := "commentary_quotations", fromPats := #["heath:u", "proof:u", "text:u"], toPat := "commentary:u",
    check := "commentary_quotations", status := .built, order := 220
    note := "Every Heath quotation citing (vol. N, p. M) in mishnah/I/NN.md and reading/I/NN.md is found in readable page text"
  }]
  routes := #[{
    check := "commentary_quotations"
    clean := "testdata/chain/E15/clean"
    plant := "testdata/chain/E15/plant-not-found"
    target := "commentary:I.1"
    key := "not_found:mishnah/I/01.md:v1p242:8528878d793a"
    keyPrefix := "not_found:"
  }]
  plants := #[
    { check := "commentary_quotations", fixture := "testdata/chain/E15/plant-store-images",
      target := "commentary:I.1", key := "input_empty:--heath" },
    { check := "commentary_quotations", fixture := "testdata/chain/E15/plant-store-absent",
      target := "commentary:I.1", key := "input_missing:--heath" },
    { check := "commentary_quotations", fixture := "testdata/chain/E15/plant-reading-missing",
      target := "commentary:I.1", key := "input_missing:reading/I/01.md" },
    { check := "commentary_quotations", fixture := "testdata/chain/E15/m3-word",
      target := "commentary:I.1", key := "not_found:mishnah/I/01.md:v1p242:6023f41fc8d5" },
    { check := "commentary_quotations", fixture := "testdata/chain/E15/m3-page",
      target := "commentary:I.1", key := "not_found:mishnah/I/01.md:v1p243:8528878d793a" },
    { check := "commentary_quotations", fixture := "testdata/chain/E15/m3-absent",
      target := "commentary:I.1", key := "not_found:mishnah/I/01.md:v1p242:640e6de6cd80" },
    { check := "commentary_quotations", fixture := "testdata/chain/E15/m3-exception-span",
      target := "commentary:I.1", key := "stale_exception:heath/E15-EXCEPTIONS.tsv:mishnah/I/01.md:v1p242:ha22628696175" },
    { check := "commentary_quotations", fixture := "testdata/chain/E15/m3-exceptions-empty",
      target := "commentary:I.1", key := "input_empty:heath/E15-EXCEPTIONS.tsv" },
    { check := "commentary_quotations", fixture := "testdata/chain/E15/m3-exceptions-malformed",
      target := "commentary:I.1", key := "input_malformed:heath/E15-EXCEPTIONS.tsv" },
    { check := "commentary_quotations", fixture := "testdata/chain/E15/m3-exceptions-nonregular",
      target := "commentary:I.1", key := "input_unreadable:heath/E15-EXCEPTIONS.tsv" }
  ]
  inputs := #["mishnah/I/NN.md", "reading/I/NN.md", "commentary:u files claimed in units/units.json", "--heath",
    "--heath:E15-EXCEPTIONS.tsv"]
  causes := #["not_found", "unchecked", "read", "stale_exception"]
  legacyCauses := #["not_found", "unchecked", "read"]
  cores := #[("commentary_quotations", .unit core)]
}

end V1.Controls.E15

/-! ## Adapter -/

namespace V1.Chain

/-- E15's edge function under its FIX5 name, so every old test calls it unchanged. The engine registers the same
    function, made from `E15.control.cores` (`All.lean`). -/
def checkCommentaryQuotations : EdgeCheckFn := V1.Controls.fileCoreAdapter (.unit V1.Controls.E15.core)

end V1.Chain
