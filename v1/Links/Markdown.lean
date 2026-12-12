import Links.Text
namespace Links
set_option maxRecDepth 10000

/-- L09: shortest closed comments only; preserve every LF and character column. -/
def maskComments (s : String) : String := Id.run do
  if !(s.contains '<') then return s
  let a := chars s
  let mut out := a
  let mut i := 0
  while i < a.size do
    match findChars a (chars "<!--") i with
    | none => break
    | some start =>
      match findChars a (chars "-->") (start+4) with
      | none => break
      | some stop =>
        for k in [start:stop+3] do
          if a[k]! != '\n' then out := out.set! k ' '
        i := stop+3
  return String.ofList out.toList

def fenceStart (s : String) : Option (Char × Nat) := Id.run do
  let a := chars s
  let start := skip a 0 (· == ' ')
  if start > 3 || start >= a.size then return none
  let c := a[start]!
  if c != '`' && c != '~' then return none
  let stop := skip a start (· == c)
  if stop-start < 3 then return none
  return some (c, stop-start)

def maskedLines (s : String) : Array String := Id.run do
  let lines := (maskComments s).splitOn "\n"
  let mut out := #[]
  let mut fence : Option (Char × Nat) := none
  for line in lines do
    let start := fenceStart line
    match fence with
    | none =>
      if start.isSome then
        fence := start
        out := out.push ""
      else out := out.push line
    | some (c, k) =>
      if let some (d, n) := start then
        if c == d && n >= k && strip (slice (chars (strip line)) n (chars (strip line)).size) == "" then
          fence := none
      out := out.push ""
  return out

def linePositions (a : Chars) : Array Nat := Id.run do
  let mut lines := Array.mkEmpty a.size
  let mut lineNo := 1
  for c in a do
    lines := lines.push lineNo
    if c == '\n' then lineNo := lineNo + 1
  return lines

def isBlankLineBreak (a : Chars) (pos : Nat) : Bool := Id.run do
  if pos >= a.size || a[pos]! != '\n' then return false
  let mut k := pos + 1
  while k < a.size && (a[k]! == ' ' || a[k]! == '\t') do k := k + 1
  return k < a.size && a[k]! == '\n'

def maskCodePreserveNewlines (s : String) : String := Id.run do
  if !s.contains '`' then return s
  let a := chars s
  let mut out := a
  let mut i := 0
  while i < a.size do
    if a[i]! != '`' then
      i := i + 1
      continue
    let stop := skip a i (· == '`')
    let k := stop - i
    let needle := Array.replicate k '`'
    let mut search := stop
    let mut closing : Option Nat := none
    while search + k <= a.size do
      if isBlankLineBreak a search then break
      if matchAt a search needle then
        let endRun := skip a search (· == '`')
        if endRun - search == k then
          closing := some endRun
          break
        else
          search := endRun
      else
        search := search + 1
    if let some pos := closing then
      for j in [i:pos] do
        if a[j]! != '\n' then out := out.set! j ' '
      i := pos
    else
      i := stop
  return String.ofList out.toList

def maskCode (s : String) : String := maskCodePreserveNewlines s

/-- Returns the closing bracket index within the same paragraph. Nested text is at most one level. -/
def bracketEnd (a : Chars) (start : Nat) (escapes nested : Bool) : Option Nat := Id.run do
  if a[start]? != some '[' then return none
  let mut i := start + 1
  let mut inner := false
  while i < a.size do
    let c := a[i]!
    if isBlankLineBreak a i then return none
    if c == '\\' && escapes then
      if i + 1 >= a.size || a[i + 1]! == '\n' then return none
      i := i + 2
    else if c == '[' then
      if !nested || inner then return none
      inner := true
      i := i + 1
    else if c == ']' then
      if !inner then return some i
      inner := false
      i := i + 1
    else i := i + 1
  return none

def referenceDef (s : String) : Option String := Id.run do
  let a := chars s
  let start := skip a 0 (· == ' ')
  if start > 3 then return none
  let some close := bracketEnd a start true false | return none
  if close == start+1 || a[close+1]? != some ':' then return none
  let i := skip a (close+2) asciiSpace
  if i >= a.size then return none
  let mut stop := i
  if a[i]! == '<' then
    if let some pos := findChars a #['>'] (i+1) then stop := pos+1
  if stop == i then stop := skip a i (fun c => !space c)
  if stop == i then return none
  let begin := skip a i (fun c => c == '<' || c == '>')
  let mut finish := stop
  while finish > begin && (a[finish-1]! == '<' || a[finish-1]! == '>') do finish := finish-1
  return some (slice a (min begin stop) finish)

def destination (a : Chars) (start : Nat) : Option String := Id.run do
  let begin := skip a start space
  if a[begin]? == some '<' then
    return (findChars a #['>'] (begin+1)).map (slice a (begin+1))
  let mut i := begin
  let mut depth := 0
  while i < a.size do
    let c := a[i]!
    if space c then break
    if c == '(' then depth := depth+1
    else if c == ')' then
      if depth == 0 then break
      depth := depth-1
    i := i+1
  return some (slice a begin i)

inductive Token where
  | plain (target : String)
  | html (value : String)
  deriving Repr, BEq, Inhabited

private def asciiLowerChar (c : Char) : Char :=
  if 'A' ≤ c && c ≤ 'Z' then Char.ofNat (c.toNat + 32) else c

private def isHtmlTagNameChar (c : Char) : Bool :=
  asciiAlpha c || asciiDigit c || c == '-' || c == ':'

private def isHtmlAttrNameChar (c : Char) : Bool :=
  !space c && c != '=' && c != '>' && c != '/' && c != '<' && c != '"' && c != '\'' && c != '`'

private def isHtmlUnquotedEnd (c : Char) : Bool :=
  space c || c == '>' || c == '<' || c == '"' || c == '\'' || c == '=' || c == '`'

def htmlValuesWithLines (s : String) (anchor : Bool) : Array (Nat × String) := Id.run do
  let a := chars s
  let lpos := linePositions a
  let names := if anchor then #["name", "id"] else #["href", "src"]
  let mut out : Array (Nat × String) := #[]
  let mut i := 0
  while i + 1 < a.size do
    if a[i]! != '<' || !asciiAlpha a[i + 1]! then
      i := i + 1
      continue
    let mut j := i + 2
    while j < a.size && isHtmlTagNameChar a[j]! do j := j + 1
    let mut tagClosed := false
    let mut tagAborted := false
    let mut tagVals : Array (Nat × String) := #[]
    while j < a.size do
      while j < a.size && space a[j]! do
        if isBlankLineBreak a j then
          tagAborted := true
          break
        j := j + 1
      if tagAborted || j >= a.size then
        tagAborted := true
        break
      if a[j]! == '>' then
        i := j + 1
        tagClosed := true
        break
      if a[j]! == '/' && a[j + 1]? == some '>' then
        i := j + 2
        tagClosed := true
        break
      if a[j]! == '<' then
        tagAborted := true
        break
      let nameStart := j
      while j < a.size && isHtmlAttrNameChar a[j]! do j := j + 1
      if j == nameStart then
        j := j + 1
        continue
      let attrName := String.ofList ((a.extract nameStart j).toList.map asciiLowerChar)
      while j < a.size && space a[j]! do
        if isBlankLineBreak a j then
          tagAborted := true
          break
        j := j + 1
      if tagAborted then break
      if a[j]? == some '=' then
        j := j + 1
        while j < a.size && space a[j]! do
          if isBlankLineBreak a j then
            tagAborted := true
            break
          j := j + 1
        if tagAborted || j >= a.size then
          tagAborted := true
          break
        let mut valStart := j
        let mut val := ""
        if a[j]! == '"' || a[j]! == '\'' then
          let q := a[j]!
          valStart := j + 1
          match findChars a #[q] valStart with
          | none =>
            tagAborted := true
            break
          | some close =>
            val := slice a valStart close
            j := close + 1
        else
          valStart := j
          while j < a.size && !isHtmlUnquotedEnd a[j]! do
            j := j + 1
          val := slice a valStart j
        if names.contains attrName && !val.isEmpty then
          let ln := lpos[min valStart (lpos.size - 1)]!
          tagVals := tagVals.push (ln, val)
    if tagClosed then
      out := out ++ tagVals
    else
      i := i + 1
  return out

def htmlValues (s : String) (anchor : Bool) : Array String :=
  (htmlValuesWithLines s anchor).map (·.2)

def docTokens (s : String) : Array (Nat × Token) := Id.run do
  let lines := maskedLines s
  let mut out : Array (Nat × Token) := #[]
  let mut keptLines : Array String := Array.mkEmpty lines.size
  for idx in [:lines.size] do
    let line := lines[idx]!
    if let some d := referenceDef line then
      out := out.push (idx + 1, .plain d)
      keptLines := keptLines.push ""
    else
      keptLines := keptLines.push line
  let docRaw := String.intercalate "\n" keptLines.toList
  let masked := maskCodePreserveNewlines docRaw
  let a := chars masked
  let raw := chars docRaw
  let lpos := linePositions a
  let mut i := 0
  while i < a.size do
    if a[i]! == '[' && (i == 0 || a[i - 1]! != '\\') then
      if let some stop := bracketEnd a i true true then
        if a[stop + 1]? == some '(' then
          if let some d := destination raw (stop + 2) then
            let ln := if i < lpos.size then lpos[i]! else 1
            out := out.push (ln, .plain d)
          i := stop + 2
          continue
    i := i + 1
  for (ln, value) in htmlValuesWithLines masked false do
    out := out.push (ln, .html value)
  return out.qsort (fun x y => x.1 < y.1)

def lineTokens (s : String) : Array Token :=
  (docTokens s).map (·.2)

/-- The two heading substitutions intentionally do not recognize backslash escapes. -/
def headingLinks (s : String) (reference : Bool) : String := Id.run do
  let a := chars s
  let mut out := ""
  let mut i := 0
  while i < a.size do
    let start := if a[i]! == '!' && a[i+1]? == some '[' then i+1 else i
    if let some stop := bracketEnd a start false true then
      let openChar := if reference then '[' else '('
      let closeChar := if reference then ']' else ')'
      if a[stop+1]? == some openChar then
        if let some finish := findChars a #[closeChar] (stop+2) then
          out := out ++ slice a (start+1) stop
          i := finish+1
          continue
    out := out.push a[i]!
    i := i+1
  return out

/-- Greedy opening run with backtracking, then lazy text and a backreference. -/
def headingBackticks (s : String) : String := Id.run do
  let a := chars s
  let mut out := ""
  let mut i := 0
  while i < a.size do
    if a[i]! == '`' then
      let mut k := skip a i (· == '`') - i
      let mut result : Option (Nat × Nat) := none
      while k > 0 do
        let mut j := i+k
        while j+k <= a.size && a[j]! != '\n' do
          if matchAt a j (Array.replicate k '`') then
            result := some (k,j)
            break
          j := j+1
        if result.isSome then break
        k := k-1
      if let some (runLen,j) := result then
        out := out ++ slice a (i+runLen) j
        i := j+runLen
        continue
    out := out.push a[i]!
    i := i+1
  return out

def headingTags (s : String) : String := Id.run do
  let a := chars s
  let mut out := ""
  let mut i := 0
  while i < a.size do
    if a[i]! == '<' then
      if let some j := findChars a #['>'] (i+1) then
        if j > i+1 then
          i := j+1
          continue
    out := out.push a[i]!
    i := i+1
  return out

def asciiPunct (c : Char) : Bool :=
  (c >= '!' && c <= '/') || (c >= ':' && c <= '@') ||
  (c >= '[' && c <= '`') || (c >= '{' && c <= '~')

def headingEscapes (s : String) : String := Id.run do
  let a := chars s
  let mut out := ""
  let mut i := 0
  while i < a.size do
    if a[i]! == '\\' && i+1 < a.size && asciiPunct a[i+1]! then i := i+1
    out := out.push a[i]!
    i := i+1
  return out

def headingUnderscores (s : String) : String := Id.run do
  let a := chars s
  let mut out := ""
  let mut i := 0
  while i < a.size do
    if a[i]! == '_' then
      let stop := skip a i (· == '_')
      if i == 0 || !word a[i-1]! || stop == a.size || !word a[stop]! then
        i := stop
        continue
      -- The second alternative can backtrack only to a non-word successor;
      -- every internal successor of this run is underscore (a word character).
    out := out.push a[i]!
    i := i+1
  return out

def headingText (s : String) : Except ReadFailure String := do
  let s := headingLinks (headingLinks s false) true
  let s := headingEscapes (headingTags (headingBackticks s))
  let s := headingUnderscores (s.replace "*" "")
  return strip (← htmlUnescape s)

def slug (s : String) : Except ReadFailure String := do
  let s := lower (← headingText s)
  return String.ofList (s.toList.filterMap fun c =>
    if c == ' ' then some '-' else if c == '-' || inRanges UnicodeData.slug_keep c then some c else none)

/-- Full ATX matching with greedy leading whitespace and lazy heading capture. -/
def atx (s : String) : Option String := Id.run do
  let a := chars s
  let start := skip a 0 (· == ' ')
  if start > 3 then return none
  let stop := skip a start (· == '#')
  if stop == start || stop-start > 6 then return none
  if stop == a.size then return some ""
  if !asciiSpace a[stop]! then return none
  let begin := skip a stop asciiSpace
  -- The greedy [ \t]+ leaves the shortest possible capture that satisfies the suffix.
  let mut ending := begin
  while ending <= a.size do
    let ws := skip a ending asciiSpace
    if ws == a.size then return some (slice a begin ending)
    if ws > ending then
      let hashes := skip a ws (· == '#')
      if hashes > ws && skip a hashes asciiSpace == a.size then return some (slice a begin ending)
    ending := ending+1
  return none

def setext (s : String) : Bool := Id.run do
  let a := chars s
  let start := skip a 0 (· == ' ')
  if start > 3 || start >= a.size then return false
  let c := a[start]!
  if c != '=' && c != '-' then return false
  return skip a (skip a start (· == c)) asciiSpace == a.size

def setextExcluded (s : String) : Bool := Id.run do
  let a := chars s
  let start := skip a 0 (· == ' ')
  if start > 3 || start >= a.size then return false
  if "#|>*+-<".contains a[start]! then return true
  let stop := skip a start decimal
  return stop > start && (a[stop]? == some '.' || a[stop]? == some ')')

abbrev AnchorSet := Std.HashSet String

def anchors (s : String) : Except ReadFailure AnchorSet := do
  let mut names : AnchorSet := {}
  let mut counts : Std.HashMap String Nat := {}
  let mut previous := ""
  let mLines := maskedLines s
  for line in mLines do
    let heading := match atx line with
      | some h => some h
      | none => if setext line && strip previous != "" && !setext previous && !setextExcluded previous
        then some (strip previous) else none
    if let some h := heading then
      let base ← slug h
      let count := counts[base]?.getD 0
      names := names.insert (if count == 0 then base else s!"{base}-{count}")
      counts := counts.insert base (count+1)
    previous := line
  let docMasked := maskCodePreserveNewlines (String.intercalate "\n" mLines.toList)
  for (_, value) in htmlValuesWithLines docMasked true do
    names := names.insert (← htmlUnescape value)
  return names
end Links
