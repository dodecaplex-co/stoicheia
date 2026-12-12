import V1.Controls.Core
import V1.Controls.Adapt
import V1.Controls.Shared.TreeInputs

namespace V1.Controls.A45
open V1 V1.Chain V1.Controls

/-! ## Core -/

private def regexAllPos (p : Base.Regex.Pattern) (s : String) : Array (Nat × Base.Regex.Match) := Id.run do
  let t := Base.str s
  let mut out := #[]
  let mut i := 0
  while i < t.size do
    match Base.Regex.matchAt p t i with
    | some m => out := out.push (i, m); i := max (i + 1) m.pos
    | none => i := i + 1
  return out

private def cap (m : Base.Regex.Match) (n : Nat) : String :=
  (m.caps[n]?.join.map Base.text).getD ""

private def word (c : Char) : Bool := c.isAlphanum || c == '_'
private def hex (s : String) : Bool :=
  s.length >= 7 && s.length <= 40 && s.toList.all (fun c => c.isDigit || ('a' <= c && c <= 'f'))

private def hexIds (s : String) : Array String := Id.run do
  let mut out := #[]
  let mut cur := ""
  for c in (s ++ " ").toList do
    if word c then cur := cur.push c
    else
      if hex cur && !out.contains cur then out := out.push cur
      cur := ""
  return out

private def decode (s : String) : String := Id.run do
  let s := (Links.htmlUnescape s).toOption.getD s
  let mut out := s.replace "&amp;" "&" |>.replace "&quot;" "\"" |>.replace "&#39;" "'"
  -- URL escapes and numeric HTML entities must not hide an id or a path separator.
  for n in [:128] do
    let c := Char.ofNat n
    let hx := String.ofList (Nat.toDigits 16 n)
    let hx := if hx.length == 1 then "0" ++ hx else hx
    out := out.replace ("%" ++ hx) (String.singleton c)
    out := out.replace ("%" ++ hx.toUpper) (String.singleton c)
    out := out.replace s!"&#{n};" (String.singleton c)
    out := out.replace ("&#x" ++ hx ++ ";") (String.singleton c)
  return out

private def maskRange (cs : Array Char) (lo hi : Nat) : Array Char := Id.run do
  let mut out := cs
  let stop := min hi out.size
  for k in [lo:stop] do
    if out[k]! != '\n' then out := out.set! k ' '
  return out

private def findParenClose (chars : Array Char) (openIdx : Nat) : Option Nat := Id.run do
  let mut k := openIdx + 1
  let mut depth := 1
  let mut inAngle := false
  let mut inDQ := false
  while k < chars.size do
    let c := chars[k]!
    if c == '\\' && k + 1 < chars.size then k := k + 2; continue
    if c == '\n' then return none
    if inDQ then
      if c == '"' then inDQ := false
    else if inAngle then
      if c == '>' then inAngle := false
    else if c == '"' then inDQ := true
    else if c == '<' then inAngle := true
    else if c == '(' then depth := depth + 1
    else if c == ')' then
      depth := depth - 1
      if depth == 0 then return some k
    k := k + 1
  return none

/-- The text with every code span blanked (newlines kept): a run of `n` backticks to the next run of exactly `n`,
    within its paragraph; a backslash-escaped backtick opens none. What renders as code text is no link, so a
    Reviewed cell holding `` `[id](url)` `` is plain text (S5 wave 2, A-45 advisory F3). -/
private def maskCodeSpans (s : String) : String := Id.run do
  let cs := s.toList.toArray
  let mut out := cs
  let mut i := 0
  while i < cs.size do
    if cs[i]! == '\\' then i := i + 2; continue
    if cs[i]! != '`' then i := i + 1; continue
    let mut n := 0
    while i + n < cs.size && cs[i + n]! == '`' do n := n + 1
    let mut j := i + n
    let mut close : Option Nat := none
    let mut stop := false
    while j < cs.size && !stop do
      if cs[j]! == '`' then
        let mut m := 0
        while j + m < cs.size && cs[j + m]! == '`' do m := m + 1
        if m == n then
          close := some (j + m)
          stop := true
        else j := j + m
      else if cs[j]! == '\n' then
        let mut k := j + 1
        while k < cs.size && (cs[k]! == ' ' || cs[k]! == '\t') do k := k + 1
        if k >= cs.size || cs[k]! == '\n' then stop := true else j := j + 1
      else j := j + 1
    match close with
    | some e =>
      out := maskRange out i e
      i := e
    | none => i := i + n
  return String.ofList out.toList

/-- A link label as Markdown matches it: trimmed, case-folded, each run of whitespace one space (CommonMark 4.7), so
    `[id][release  record]` resolves to `[release record]: ...` (S5 wave 2, A-45 advisory F2). -/
private def normLabel (s : String) : String :=
  let spaced := String.ofList ((trimStr s).toLower.toList.map fun c => if c.isWhitespace then ' ' else c)
  String.intercalate " " ((spaced.splitOn " ").filter (!·.isEmpty))

private def refDefRx : Base.Regex.Pattern :=
  Base.Regex.const "(?m)^[ \\t]*\\[([^]\\n]+)\\]:[ \\t]*(?:\\r?\\n[ \\t]*)?<?([^ \\t>\\n]+)>?"

private def parseRefs (s : String) : Std.HashMap String String := Id.run do
  let mut refs : Std.HashMap String String := {}
  for (_, m) in regexAllPos refDefRx s do
    refs := refs.insert (normLabel (cap m 0)) (cap m 1)
  return refs

private def linksWithRefs (refs : Std.HashMap String String) (raw s : String) (includeRefDefs : Bool) :
    Array (String × String) := Id.run do
  let mut out := #[]
  let rawChars := raw.toList.toArray
  let chars := s.toList.toArray
  let mut masked := chars
  if includeRefDefs then
    for (start, m) in regexAllPos refDefRx s do
      out := out.push ("", decode (cap m 1))
      masked := maskRange masked start m.pos
  let mut i := 0
  while i < chars.size do
    if masked[i]! != '[' || (i > 0 && chars[i - 1]! == '\\') then
      i := i + 1; continue
    if let some stop := Links.bracketEnd chars i true true then
      let label := String.ofList (rawChars.extract (i + 1) stop).toList
      if chars[stop + 1]? == some '(' then
        let mut dStart := stop + 2
        while dStart < chars.size && (chars[dStart]! == ' ' || chars[dStart]! == '\t') do dStart := dStart + 1
        if let some url := Links.destination chars dStart then
          out := out.push (decode label, decode url)
          if let some closeIdx := findParenClose chars (stop + 1) then
            masked := maskRange masked (stop + 1) (closeIdx + 1)
            i := closeIdx + 1; continue
      else if chars[stop + 1]? == some '[' then
        if let some refStop := Links.bracketEnd chars (stop + 1) true false then
          let ref := String.ofList (rawChars.extract (stop + 2) refStop).toList
          let ref := if ref.isEmpty then label else ref
          if let some url := refs[normLabel ref]? then
            out := out.push (decode label, decode url)
            masked := maskRange masked (stop + 1) (refStop + 1)
            i := refStop + 1; continue
      -- A shortcut reference: `[label]` not before a link label (`[label]:` inside a row too), or before a `(` that
      -- opened no inline link. A definition line is masked above.
      let labelFollows := chars[stop + 1]? == some '[' && (Links.bracketEnd chars (stop + 1) true false).isSome
      if !labelFollows then
        if let some url := refs[normLabel label]? then
          out := out.push (decode label, decode url)
          i := stop + 1; continue
    i := i + 1
  for (_, token) in Links.docTokens s do
    match token with
    | .plain url | .html url => out := out.push ("", decode url)
  for (start, m) in regexAllPos (Base.Regex.const "(?is)<a\\b[^>]*>(.*?)</a\\s*>") s do
    let mut gt := start
    while gt < chars.size && chars[gt]! != '>' do gt := gt + 1
    let inner := cap m 0
    let label := if gt + 1 + inner.length <= rawChars.size then
      String.ofList (rawChars.extract (gt + 1) (gt + 1 + inner.length)).toList else inner
    out := out.push (decode label, "")
  for (_, m) in regexAllPos (Base.Regex.const "(?is)\\bhref\\s*=\\s*[\"']([^\"']*)[\"']") s do
    out := out.push ("", decode (cap m 0))
  -- Every URL of the text, in a destination or any attribute, is a URL for `commit_url`; only a URL of the bare text
  -- (below, tags and destinations masked) is also a link label.
  for (_, m) in regexAllPos (Base.Regex.const "(?i)(https?://[^\\s<>\"')\\]]+)") s do
    out := out.push ("", decode (cap m 0))
  for (start, m) in regexAllPos (Base.Regex.const "(?is)</?[a-z][a-z0-9-]*(?:\\s[^>]*|/)?>") s do
    masked := maskRange masked start m.pos
  let bareText := String.ofList masked.toList
  for (_, m) in regexAllPos (Base.Regex.const "(?i)<([a-z][a-z0-9+.-]*:[^\\s<>]+)>") bareText do
    let u := decode (cap m 0)
    out := out.push (u, u)
  for (_, m) in regexAllPos (Base.Regex.const "(?i)(https?://[^\\s<>\"')\\]]+)") bareText do
    let u := decode (cap m 0)
    out := out.push (u, u)
  return out

private def urlIds (url : String) (known : Array String) : Array String := Id.run do
  let u := decode url
  let mut out := known.filter (fun k => containsSub u k)
  let low := u.toLower
  -- Check the actual authority, not a host name occurring in a query or another host.
  let low := if low.startsWith "//" then "https:" ++ low else low
  let afterScheme := (low.splitOn "://").drop 1
  if let hostPath :: _ := afterScheme then
    let authority := (hostPath.splitOn "/").headD ""
    let host := ((authority.splitOn "@").getLast!.splitOn ":").headD ""
    -- review-b1 A45-01: GitHub serves www.github.com as github.com.
    if host == "github.com" || host == "www.github.com" then
      let segs := hostPath.splitOn "/" |>.toArray
      for i in [:segs.size] do
        if #["commit", "tree", "blob", "compare"].contains segs[i]!.toLower then
          if let some tail := segs[i + 1]? then
            out := out ++ hexIds tail
  return out

def core (inp : CoreIn) (u : BookIUnit) : IO CoreOut := Shared.withTreeInputs inp do
  let page := s!"book/I/{pad2 u.num}.md"
  let record := s!"review/I/{pad2 u.num}.toml"
  let mut fs := #[]
  let mut texts : Array String := #[]
  for rel in #[page, record] do
    match ← inp.readDeclared rel with
    | .error f => fs := fs.push f; texts := texts.push ""
    | .ok s =>
      if (trimStr s).isEmpty then fs := fs.push (inputEmpty rel "empty input")
      texts := texts.push s
  if !fs.isEmpty then return .ofFindings fs
  let doc ← match parseTomlStr texts[1]! with
    | .ok d => pure d
    | .error e => return .ofFindings #[inputMalformed record e]
  let some rev := valField? doc "review"
    | return .ofFindings #[inputMalformed record "missing [review]"]
  let some commit := valFieldStr? rev "commit"
    | return .ofFindings #[inputMalformed record "missing string review.commit"]
  if !hex commit then return .ofFindings #[inputMalformed record "review.commit must be a 7-40 lowercase hex id"]
  for k in #["read", "run", "gate"] do
    if let some v := valField? rev k then
      if (valStr? v).isNone then return .ofFindings #[inputMalformed record s!"review.{k} must be a string"]
  let known := hexIds (String.intercalate " " ([commit] ++ ["read", "run", "gate"].map (fun k => (valFieldStr? rev k).getD "")))
  let txt := texts[0]!
  let reviewed := (txt.splitOn "\n").filter fun ln =>
    let cells := ln.splitOn "|"
    let first := if (trimStr ln).startsWith "|" then cells[1]? else cells[0]?
    ln.contains '|' && first.map trimStr == some "Reviewed"
  if reviewed.isEmpty then fs := fs.push { key := "no_reviewed_row", msg := s!"{page}: expected one Reviewed row" }
  if reviewed.length > 1 then fs := fs.push { key := "reviewed_rows", msg := s!"{page}: {reviewed.length} Reviewed rows" }
  let refs := parseRefs txt
  let allLinks := linksWithRefs refs txt txt true
  -- A Reviewed row is scanned for link syntax with its own code spans blanked (code text renders as no link, and an
  -- unclosed backtick on another row cannot mask this row), while link labels are read from the raw row so code-formatted
  -- ids inside a real link are still caught; `allLinks` above keeps raw text for `commit_url`.
  for row in reviewed do
    -- Reference definitions may occur outside the table row; resolve via refs without scanning definitions as row links.
    let rowLinks := linksWithRefs refs row (maskCodeSpans row) false
    for (label, _) in rowLinks do
      let label := (Links.headingText label).toOption.getD label
      for id in hexIds label do
        let key := mkKey "commit_linked" [hashAnchor id]  -- ADAPT A-45 item 2: the id in msg
        if !fs.any (·.key == key) then fs := fs.push { key, msg := s!"{page}: Reviewed id {id} is linked" }
  for (_, url) in allLinks do
    for id in urlIds url known do
      let key := mkKey "commit_url" [hashAnchor id]
      if !fs.any (·.key == key) then fs := fs.push { key, msg := s!"{page}: URL names private commit {id}" }
  return .ofFindings fs

def control : Control := {
  id := "A-45", family := "edition", scope := "unit"
  control := "Reviewed commit ids are plain text", redWhen := "a commit id is linked or a private history URL is published"
  upstream := "record and page", release := "all"
  edges := #[{ id := "page_commit_plain", check := "page_commit_plain", fromPats := #["record:u"], toPat := "page:u", status := .built, order := 340 }]
  routes := #[{ check := "page_commit_plain", clean := "testdata/chain/A-45/clean", plant := "testdata/chain/A-45/plant-commit-linked", target := "page:I.1", key := "commit_linked:h924592b9b103" }]
  plants := #[
    { check := "page_commit_plain", fixture := "testdata/chain/A-45/plant-formatted", target := "page:I.1", key := "commit_linked:h924592b9b103" },
    { check := "page_commit_plain", fixture := "testdata/chain/A-45/plant-record-unreadable", target := "page:I.1", key := "input_unreadable:review/I/01.toml" },
    { check := "page_commit_plain", fixture := "testdata/chain/A-45/plant-ref-link", target := "page:I.1", key := "commit_linked:h924592b9b103" },
    { check := "page_commit_plain", fixture := "testdata/chain/A-45/plant-autolink", target := "page:I.1", key := "commit_linked:h924592b9b103" },
    { check := "page_commit_plain", fixture := "testdata/chain/A-45/plant-html-anchor", target := "page:I.1", key := "commit_linked:h924592b9b103" },
    { check := "page_commit_plain", fixture := "testdata/chain/A-45/plant-tree-url", target := "page:I.1", key := "commit_url:h525f962015c7" },
    { check := "page_commit_plain", fixture := "testdata/chain/A-45/plant-no-row", target := "page:I.1", key := "no_reviewed_row" },
    { check := "page_commit_plain", fixture := "testdata/chain/A-45/plant-page-missing", target := "page:I.1", key := "input_missing:book/I/01.md" },
    { check := "page_commit_plain", fixture := "testdata/chain/A-45/plant-record-missing", target := "page:I.1", key := "input_missing:review/I/01.toml" },
    { check := "page_commit_plain", fixture := "testdata/chain/A-45/plant-unreadable", target := "page:I.1", key := "input_unreadable:book/I/01.md" },
    { check := "page_commit_plain", fixture := "testdata/chain/A-45/plant-malformed", target := "page:I.1", key := "input_malformed:review/I/01.toml" },
    { check := "page_commit_plain", fixture := "testdata/chain/A-45/plant-empty", target := "page:I.1", key := "input_empty:book/I/01.md" },
    { check := "page_commit_plain", fixture := "testdata/chain/A-45/plant-www-tree-url", target := "page:I.1", key := "commit_url:h525f962015c7" }]
  inputs := #["book/I/NN.md", "review/I/NN.toml"]
  causes := #["commit_linked", "commit_url", "no_reviewed_row", "reviewed_rows"]
  cores := #[("page_commit_plain", .unit core)]
}
end V1.Controls.A45

/-! ## Adapter -/
