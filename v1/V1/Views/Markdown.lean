import V1.Views.Helpers
namespace V1.Views

abbrev Owner := Nat × Option Nat
structure InlineParagraph where
 text : String := ""
 offsets : Array Nat := #[]
 paragraph : Bool := false
 deriving Inhabited
structure MarkdownState where
 blocks : Array InlineParagraph := #[]
 body : String := ""
 offsets : Array Nat := #[]
 owner : Option Owner := none
 deriving Inhabited

def flushMarkdown (s : MarkdownState) (paragraph : Bool := true) : MarkdownState :=
 {blocks := if s.body.isEmpty then s.blocks else s.blocks.push {text := s.body,offsets := s.offsets,paragraph := paragraph && s.owner == some (0,none)}}
def emitMarkdown (s : MarkdownState) (body : String) (offsets : Array Nat) (owner : Owner) (newline : Nat) : MarkdownState :=
 let s := if s.owner == some owner then s else flushMarkdown s
 {s with body := s.body ++ (if s.body.isEmpty then "" else "\n") ++ body, offsets := s.offsets ++ (if s.body.isEmpty then #[] else #[newline]) ++ offsets,owner := some owner}

def atxLine := "^ {0,3}#{1,6}(?:[ \\t]|$)"
def listLine := "^( {0,3})(?:([-+*])|(\\d{1,9})[.)])([ \\t]+)(.*)$"
def fenceLine := "^ {0,3}(`{3,}|~{3,})(.*)$"
def thematicLine := "^ {0,3}([-*_])(?:[ \\t]*\\1){2,}[ \\t]*$"
def setextLine := "^ {0,3}(?:=+|-+)[ \\t]*$"
def htmlBlockTags := "address|article|aside|base|basefont|blockquote|body|caption|center|col|colgroup|dd|details|dialog|dir|div|dl|dt|fieldset|figcaption|figure|footer|form|frame|frameset|h[1-6]|head|header|hr|html|iframe|legend|li|link|main|menu|menuitem|nav|noframes|ol|optgroup|option|p|param|search|section|summary|table|tbody|td|tfoot|th|thead|title|tr|track|ul"
def htmlTagLine := "(?:<[A-Za-z][A-Za-z0-9-]*(?:[ \\t]+[A-Za-z_:][\\w.:-]*(?:[ \\t]*=[ \\t]*(?:[^\\s\"'=<>`]+|'[^']*'|\"[^\"]*\"))?)*[ \\t]*/?>|</[A-Za-z][A-Za-z0-9-]*[ \\t]*>)[ \\t]*$"
def htmlBlocks : Array (String × Option String) := #[
 ("^<(?:pre|script|style|textarea)(?:[ \\t>]|$)",some "</(?:pre|script|style|textarea)>"), ("^<!--",some "-->"),("^<\\?",some "\\?>"),("^<![A-Za-z]",some ">"),("^<!\\[CDATA\\[",some "\\]\\]>"), ("^</?(?:" ++ htmlBlockTags ++ ")(?:[ \\t>]|/>|$)",none)]
def indentation (s : String) : Nat := (s.toList.foldl (fun n c => if c == '\t' then (n/4+1)*4 else n+1) 0)

/-- Python splitlines(keepends=True), followed by rstrip("\r\n"), retaining
    offsets into the original source. Non-CR/LF boundaries remain in the body. -/
def markdownLines (text : String) : Array (String × Nat) := Id.run do
 let a := Fidelity.chars text
 let mut out := #[]
 let mut start := 0; let mut pos := 0
 while pos < a.size do
  if (#[10,11,12,13,28,29,30,133,8232,8233] : Array Nat).contains a[pos]!.toNat then
   pos := pos + (if a[pos]! == '\r' && a[pos+1]? == some '\n' then 2 else 1)
   out := out.push (rstrip (slice text start pos) "\r\n",start)
   start := pos
  else pos := pos+1
 if start < a.size then out := out.push (drop text start,start)
 return out

/-- Native source-offset-preserving block scanner used by modernSpan. Lists, quotations, literal fences and all seven raw-HTML block kinds retain ownership. -/
def markdownParagraphs (text : String) : Array InlineParagraph := Id.run do
 let lines := markdownLines text
 let mut state : MarkdownState := {}
 let mut listItem : Option (Nat × Nat × Nat) := none
 let mut listNumber := 0
 let mut fence : Option (String × Nat × Owner) := none
 let mut html : Option (Option String × Owner) := none
 for lineIndex in [:lines.size] do
  let (raw,lineStart) := lines[lineIndex]!
  let mut pos := 0; let mut quote := 0
  let a := Fidelity.chars raw
  repeat
   let mut mark := pos
   while mark < a.size && mark-pos < 3 && a[mark]! == ' ' do mark := mark+1
   if mark >= a.size || a[mark]! != '>' then break
   mark := mark+1
   if mark < a.size && " \t".contains a[mark]! then mark := mark+1
   pos := mark; quote := quote+1
  let base := drop raw pos
  let baseSource := (Array.range base.length).map (fun j => lineStart+pos+j)
  let mut body := base; let mut source := baseSource
  let mut own : Owner := (quote,none)
  let mut consumed := false
  repeat
   body := base; source := baseSource
   let literal := fence.isSome || html.isSome
   let mut listed := (rx listLine body)[0]?
   let interrupts := state.owner.isSome && !(listItem.any (fun (q,_,_) => q == quote))
   if let some m := listed then
    if interrupts && ((trim (group body m "5")).isEmpty || (!(group body m "3").isEmpty && (group body m "3").toNat?.getD 0 != 1)) then listed := none
   -- A marker in a literal block still goes through container continuation.
   -- Treating it as a fresh item (or retaining its old item unconditionally)
   -- closes fences/HTML too early. Match markdown_blocks' branch order.
   if let some m := listed.filter (fun _ => !literal) then
    listNumber := listNumber+1
    let indent := (m.group? "5").map (·.1) |>.getD 0
    listItem := some (quote,listNumber,indent)
    body := group body m "5"; source := source.extract indent source.size
    own := (quote,some listNumber)
   else if let some (q,k,indent) := listItem then
    if q == quote && !(trim body).isEmpty then
     let leading := body.length-(lstrip body " ").length
     let owner : Owner := (quote,some k)
     if leading >= indent then body := drop body indent; source := source.extract indent source.size; own := owner
     else if !literal && state.owner == some owner then own := owner
     else listItem := none; own := (quote,none)
    else if q == quote && literal then own := (quote,some k)
    else
     if q != quote then listItem := none
     own := (quote,none)
   else own := (quote,none)
   let startsBlock := (trim body).isEmpty || listed.isSome || hasMatch atxLine body || hasMatch fenceLine body || fullmatch thematicLine body || fullmatch setextLine body || hasMatch "^ {0,3}<!--" body
   if !literal then
    if let some (q,_) := state.owner then
     if quote < q && !startsBlock then own := state.owner.get!
   if let some (char,width,owner) := fence then
    if own != owner then fence := none; continue
    if fullmatch (" {0,3}" ++ escapeRX char ++ "{" ++ toString width ++ ",}[ \\t]*") body then fence := none
    consumed := true; break
   if let some (end_,owner) := html then
    if own != owner then html := none; continue
    if (end_.isNone && (trim body).isEmpty) || end_.any (fun pat => !(rx pat body 2).isEmpty) then html := none
    consumed := true; break
   break
  if consumed then continue
  let content := lstrip body " \t"
  let leading := slice body 0 (body.length-content.length)
  if !(trim body).isEmpty && indentation leading >= 4 && !(state.body != "" && state.owner == some own) then state := flushMarkdown state; continue
  if indentation leading <= 3 then
   let mut htmlStart : Option (Option String) := none
   for (pat,end_) in htmlBlocks do
    if !(rx pat content 2).isEmpty then htmlStart := some end_; break
   if htmlStart.isNone && !(state.body != "" && state.owner == some own) && fullmatch htmlTagLine content then htmlStart := some none
   if let some end_ := htmlStart then
    state := flushMarkdown state
    if end_.isNone || end_.any (fun pat => (rx pat content 2).isEmpty) then html := some (end_,own)
    continue
  if listItem.isSome && own == (quote,none) && !(trim body).isEmpty then listItem := none
  if let some opened := (rx fenceLine body)[0]? then
   let mark := group body opened "1"
   if !(mark.startsWith "`" && contains (group body opened "2") "`") then
    state := flushMarkdown state
    fence := some (slice mark 0 1,mark.length,own)
    continue
  if (trim body).isEmpty then state := flushMarkdown state; continue
  if fullmatch setextLine body then state := flushMarkdown state false; continue
  if fullmatch thematicLine body then state := flushMarkdown state; continue
  if hasMatch atxLine body then
   state := flushMarkdown state
   state := {state with blocks := state.blocks.push {text := body,offsets := source}}
   continue
  state := emitMarkdown state body source own (lineStart-1)
 return (flushMarkdown state).blocks

def tableCells (line : String) : Array (Nat × Nat) × Bool := Id.run do
 let a := Fidelity.chars line
 let mut pipes := #[]; let mut slashes := 0
 for i in [:a.size] do
  if a[i]! == '\\' then slashes := slashes+1; continue
  if a[i]! == '|' && slashes % 2 == 0 then pipes := pipes.push i
  slashes := 0
 if pipes.isEmpty then return (#[(0,a.size)],false)
 let edges : Array Int := #[-1] ++ pipes.map Int.ofNat ++ #[Int.ofNat a.size]
 let mut cells := (Array.range (edges.size-1)).map (fun k => ((edges[k]!+1).toNat,edges[k+1]!.toNat))
 if (trim (slice line 0 pipes[0]!)).isEmpty then cells := cells.extract 1 cells.size
 if !cells.isEmpty && (trim (drop line (pipes.back!+1))).isEmpty then cells := cells.pop
 return (cells,true)

def beforeTable (block : InlineParagraph) : Option InlineParagraph := Id.run do
 let ls := (block.text.splitOn "\n").toArray
 let mut offset := 0
 for k in [:ls.size-1] do
  let (header,hp) := tableCells ls[k]!
  let (delim,dp) := tableCells ls[k+1]!
  if (hp || dp) && header.size == delim.size && !delim.isEmpty && delim.all (fun (a,b) => fullmatch ":?-+:?" (trim (slice ls[k+1]! a b))) then
   if offset <= 1 then return none
   return some {block with text := slice block.text 0 (offset-1),offsets := block.offsets.extract 0 (offset-1)}
  offset := offset+ls[k]!.length+1
 return some block

def punctuation (c : Char) : Bool := c.toNat >= 33 && c.toNat <= 126 && !c.isAlphanum

def referenceTitle (text : String) : Bool := Id.run do
 let a := Fidelity.chars text
 if a.size < 2 then return false
 let closer := if a[0]! == '(' then ')' else a[0]!
 if !("\"'(".contains a[0]!) || a.back! != closer then return false
 let mut i := 1
 while i < a.size-1 do
  if a[i]! == '\\' && i+1 < a.size && punctuation a[i+1]! then i := i+2
  else if a[i]! == closer then return false
  else i := i+1
 return i == a.size-1

def referenceDefinitionTitle (line : String) : Option Bool := Id.run do
 let some m := (rx "^ {0,3}\\[((?:\\\\.|[^\\[\\]\\\\]){1,999})\\]:" line)[0]? | return none
 if (trim (group line m "1")).isEmpty then return none
 let a := Fidelity.chars line
 let mut i := m.stop
 while i < a.size && " \t".contains a[i]! do i := i+1
 if i == a.size then return none
 if a[i]! == '<' then
  i := i+1
  while i < a.size && a[i]! != '>' do
   if a[i]! == '<' || a[i]!.toNat < 32 then return none
   i := i + (if a[i]! == '\\' && i+1 < a.size && punctuation a[i+1]! then 2 else 1)
  if i == a.size then return none
  i := i+1
 else
  let start := i; let mut depth : Int := 0
  while i < a.size && !" \t".contains a[i]! do
   if a[i]! == '\\' && i+1 < a.size && punctuation a[i+1]! then i := i+2; continue
   if a[i]! == '(' then depth := depth+1
   else if a[i]! == ')' then depth := depth-1; if depth < 0 then return none
   else if a[i]! == '<' || a[i]!.toNat < 32 then return none
   i := i+1
  if i == start || depth != 0 then return none
 if i == a.size then return some false
 if !" \t".contains a[i]! then return none
 let tail := trim (drop line i)
 if tail.isEmpty then return some false
 if referenceTitle tail then return some true else return none

def referenceDefinitionsEnd (text : String) : Nat := Id.run do
 let ls := (text.splitOn "\n").toArray
 let mut k := 0; let mut pos := 0; let mut end_ := 0
 while k < ls.size do
  let some titled := referenceDefinitionTitle ls[k]! | break
  end_ := pos+ls[k]!.length
  pos := end_+1
  if !titled && k+1 < ls.size then
   let title := ls[k+1]!
   if hasMatch "^ {0,3}\\S" title && referenceTitle (lstrip title " ") then
    end_ := pos+title.length; pos := end_+1; k := k+1
  k := k+1
 return end_

/-- Select the original paragraph, never a table cell, code block, list item, quotation or raw HTML body; remove leading valid reference definitions only. -/
def modernSpan (text : String) : Option (Nat × Nat) := Id.run do
 for block in markdownParagraphs text do
  if !block.paragraph then continue
  let some block := beforeTable block | continue
  let start := referenceDefinitionsEnd block.text
  let content := lstrip (drop block.text start) " \t\n"
  if content.startsWith "**The modern way.**" then
   let first := block.text.length-content.length
   return some (block.offsets[first]!,block.offsets.back!+1)
 return none

def insertModernFigure (text img book : String) (n : Nat) : M String := do
 let some (_,end_) := modernSpan text | badAt s!"mishnah/{book}/{pad n}.md" "missing-modern-paragraph" s!"figures/{book}/{pad n}-modern.svg exists but no paragraph 'The modern way'"
 let rest := lstrip (drop text end_) "\n"
 return slice text 0 end_ ++ "\n\n" ++ img ++ (if rest.isEmpty then "" else "\n\n" ++ rest)

def withoutMarkers (text : String) : String := rxSub "<!-- (?:/?count(?::[A-Za-z0-9]+(?:[-:][A-Za-z0-9]+)*)?) -->" (fun _ => "") text
end V1.Views
