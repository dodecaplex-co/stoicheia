import Links.Markdown
import Links.Paths

namespace Links
set_option maxRecDepth 10000

inductive FileKind where
  | regular | directory | symlink | fifo | other
  deriving Repr, BEq, Inhabited

structure Metadata where
  present : Bool := true
  kind : FileKind := .regular
  deriving Repr, BEq, Inhabited

inductive Request where
  | source (index : Nat) (path : String)
  | markdown (path : String)
  | raw (path : String)
  | stat (path : String)
  | listing (path : String)
  deriving Repr, BEq, Inhabited

structure Facts where
  sources : Std.HashMap Nat (Except ReadFailure ByteArray) := {}
  markdown : Std.HashMap String (Except ReadFailure ByteArray) := {}
  raw : Std.HashMap String (Except ReadFailure ByteArray) := {}
  metadata : Std.HashMap String (Except ReadFailure Metadata) := {}
  listings : Std.HashMap String (Except ReadFailure (Array String)) := {}

inductive Problem where
  | outside
  | missing (path : String) (pageContext : Option (String × String))
  | spelling (path component : String)
  | folderAnchor (path anchor : String)
  | markdownAnchor (path anchor : String) (hint : Option String)
  | nonMarkdownAnchor (path anchor : String)
  | backwards (anchor : String)
  | lineRange (path anchor : String) (lines : Nat)
  deriving Repr, BEq, Inhabited

structure Finding where
  source : String
  line : Nat
  target : String
  problem : Problem
  deriving Repr, BEq, Inhabited

structure Cache where
  anchors : Std.HashMap String AnchorSet := {}
  rawCounts : Std.HashMap String Nat := {}

structure Progress where
  sourceIndex : Nat := 0
  tokens : Option (Array (Nat × Token)) := none
  tokenIndex : Nat := 0
  checked : Nat := 0
  findings : Array Finding := #[]
  cache : Cache := {}

structure Snapshot where
  root : String := "/"
  sources : Array String := #[]
  facts : Facts := {}
  progress : Progress := {}

inductive Outcome where
  | clean
  | broken
  | inputError (failure : ReadFailure)
  | pending (request : Request)
  deriving Repr, BEq, Inhabited

structure Report where
  checked : Nat := 0
  sourceCount : Nat := 0
  findings : Array Finding := #[]
  outcome : Outcome
  progress : Progress := {}

inductive Stop where
  | need (request : Request)
  | error (failure : ReadFailure)

abbrev CheckM := ReaderT Facts (ExceptT Stop (StateM Cache))

def liftRead (e : Except ReadFailure α) : CheckM α :=
  match e with
  | .ok v => pure v
  | .error f => throw (.error f)

def getStat (path : String) : CheckM Metadata := do
  if path.contains '\x00' then return {present := false}
  match (← read).metadata[path]? with
  | none => throw (.need (.stat path))
  | some e => liftRead e

def getListing (path : String) : CheckM (Array String) := do
  match (← read).listings[path]? with
  | none => throw (.need (.listing path))
  | some e => liftRead e

def getAnchors (path : String) : CheckM AnchorSet := do
  if let some names := (← get).anchors[path]? then return names
  let some data := (← read).markdown[path]? | throw (.need (.markdown path))
  let bytes ← liftRead data
  let text ← liftRead (decodeText bytes)
  let names ← liftRead (anchors text)
  modify fun c => {c with anchors := c.anchors.insert path names}
  return names

def getRawCount (path : String) : CheckM Nat := do
  if let some count := (← get).rawCounts[path]? then return count
  let some data := (← read).raw[path]? | throw (.need (.raw path))
  let bytes ← liftRead data
  let count := rawLineCount bytes
  modify fun c => {c with rawCounts := c.rawCounts.insert path count}
  return count

def checkAnchor (target anchor : String) (kind : FileKind) : CheckM (Option Problem) := do
  let mut target := target
  if kind == .directory then
    let readme := appendPath target "README.md"
    let info ← getStat readme
    if !info.present || info.kind != .regular then return some (.folderAnchor target anchor)
    target := readme
  if isMarkdown target then
    let names ← getAnchors target
    if names.contains anchor then return none
    let lowered := lower anchor
    let near := names.toArray.find? (fun n => lower n == lowered)
    return some (.markdownAnchor target anchor near)
  else
    let some (first, last) := lineAnchor anchor | return some (.nonMarkdownAnchor target anchor)
    let count ← getRawCount target
    let first ← liftRead (decimalNat first)
    let last ← liftRead (decimalNat last)
    if first > last then return some (.backwards anchor)
    if first < 1 || last > count then return some (.lineRange target anchor count)
    return none

def checkTarget (root source target : String) : CheckM (Option Problem) := do
  let page := fragmentPage root source
  let (path, anchor) := splitTarget target
  let target := targetPath root page path
  let some parts := relativeParts root target | return some .outside
  let info ← getStat target
  if !info.present then
    return some (.missing target (if page != source then some (page, source) else none))
  let mut parent := root
  for part in parts do
    let entries ← getListing parent
    if !entries.contains part then return some (.spelling target part)
    parent := appendPath parent part
  if anchor == "" then return none
  checkAnchor target anchor info.kind

/-- Pure, resumable evaluation. Missing facts become requests, never speculative reads.
    The checkpoint advances only after an occurrence has completed. -/
def check (input : Snapshot) : Report := Id.run do
  let mut p := input.progress
  while p.sourceIndex < input.sources.size do
    let source := input.sources[p.sourceIndex]!
    if p.tokens.isNone then
      match input.facts.sources[p.sourceIndex]? with
      | none => return report p (.pending (.source p.sourceIndex source))
      | some (.error f) => return report p (.inputError f)
      | some (.ok b) =>
        match decodeText b with
        | .error f => return report p (.inputError f)
        | .ok text => p := {p with tokens := some (docTokens text), tokenIndex := 0}
    let tokens := p.tokens.getD #[]
    if p.tokenIndex >= tokens.size then
      p := {p with sourceIndex := p.sourceIndex + 1, tokens := none, tokenIndex := 0}
      continue
    let (lineNo, tok) := tokens[p.tokenIndex]!
    let target := match tok with
      | .plain s => Except.ok s
      | .html s => htmlUnescape s
    match target with
    | .error f => return report p (.inputError f)
    | .ok target =>
      if !included target then
        p := {p with tokenIndex := p.tokenIndex + 1}
        continue
      let (result, cache) := ((checkTarget input.root source target).run input.facts).run p.cache
      p := {p with cache}
      match result with
      | .error (.need req) => return report p (.pending req)
      | .error (.error f) => return report p (.inputError f)
      | .ok problem =>
        p := {p with checked := p.checked + 1, tokenIndex := p.tokenIndex + 1}
        if let some problem := problem then
          p := {p with findings := p.findings.push {source, line := lineNo, target, problem}}
  return report p (if p.findings.isEmpty then .clean else .broken)
where
  report (p : Progress) (outcome : Outcome) : Report :=
    {checked := p.checked, sourceCount := input.sources.size, findings := p.findings, outcome, progress := p}

def problemText (root : String) : Problem → String
  | .outside => "leads outside the repository"
  | .missing path context =>
    s!"no such file: {display root path}" ++ match context with
      | none => ""
      | some (page, source) => s!" (from {display root page}, where {display root source} is read)"
  | .spelling path component => s!"{display root path}: {pythonRepr component} is spelled otherwise on disk, and GitHub minds the case"
  | .folderAnchor path anchor => s!"#{anchor}: {display root path}/ is a folder with no README.md to hold it"
  | .markdownAnchor path anchor hint =>
    s!"no heading or anchor #{anchor} in {display root path}" ++ (match hint with
      | none => ""
      | some name => s!" (did you mean #{name}?)")
  | .nonMarkdownAnchor path anchor => s!"#{anchor}: in {display root path}, which is not Markdown, an anchor is a line, #L12"
  | .backwards anchor => s!"#{anchor}: the lines run backwards"
  | .lineRange path anchor lines => s!"#{anchor}: {display root path} has {lines} lines"

def findingText (root : String) (f : Finding) : String :=
  s!"{display root f.source}:{f.line}: {f.target}: {problemText root f.problem}\n"

def summaryText (r : Report) : String :=
  if r.findings.isEmpty then s!"✓ links: all {r.checked} relative links and anchors in {r.sourceCount} Markdown files resolve\n"
  else s!"✗ {r.findings.size} of {r.checked} links in {r.sourceCount} Markdown files are broken\n"

/-- A complete byte contract, also used by pure tests. Pending reports have no summary. -/
def render (root : String) (r : Report) : String × String × UInt32 :=
  let out := String.join (r.findings.toList.map (findingText root))
  match r.outcome with
  | .clean => (out ++ summaryText r, "", 0)
  | .broken => (out ++ summaryText r, "", 1)
  | .inputError f => (out, s!"links: input error: {f.className}\n", 2)
  | .pending _ => (out, "", 2)
end Links
