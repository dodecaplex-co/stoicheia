import V1.Common
import V1.Prove
import Fidelity.Scan
import Fidelity.Regex
import Links
import Verify.Model

namespace V1

private def expectedBookINums : Array Nat :=
  (Array.range 48).map (· + 1)

def propNumFromName (prefixStr suffixStr name : String) : Option Nat := do
  if !name.startsWith prefixStr || !name.endsWith suffixStr then none
  if name.length < prefixStr.length + suffixStr.length then none
  let midLen := name.length - prefixStr.length - suffixStr.length
  let mid := String.ofList ((name.toList.drop prefixStr.length).take midLen)
  if mid.length != 2 || !mid.toList.all Char.isDigit then none
  let n ← mid.toNat?
  if 1 ≤ n && n ≤ 48 then some n else none

def readBookIRaw (tree : System.FilePath) (rel : String) : IO (Except String String) := do
  match ← readTreeUtf8 tree rel with
  | .error e => return .error e
  | .ok s =>
    if s.contains '\r' then return .error s!"carriage return in {rel}"
    return .ok s

private def htmlRemove (s : String) : String := Id.run do
  let a := Fidelity.chars s
  let mut i := 0
  let mut r := ""
  while i < a.size do
    if Fidelity.starts a i "<!--" then
      let mut j := i + 4
      while j < a.size && !Fidelity.starts a j "-->" do j := j + 1
      if j < a.size then i := j + 3 else r := r.push (Fidelity.ch a i); i := i + 1
    else
      r := r.push (Fidelity.ch a i); i := i + 1
  return r

def parseHeathText (raw : String) : Except String (String × String) := do
  let text := Fidelity.universal raw
  let stripped := htmlRemove text
  let ps := stripped.splitOn "\n\n"
    |>.map Fidelity.trim
    |>.filter (fun s => !s.isEmpty && !s.startsWith "# ")
    |>.map Fidelity.norm
  if ps.isEmpty then throw "Heath file has no enunciation"
  let enun := Fidelity.norm (Fidelity.trim (ps.head!.replace "*" ""))
  let proof := Fidelity.norm (" ".intercalate ps.tail)
  return (enun, proof)

structure PropDeclMeta where
  exists_ : Bool := false
  module : String := ""
  doc? : Option String := none
  selEndLine : Nat := 0
  selEndCol : Nat := 0
  endLine : Nat := 0
  nextDeclLine? : Option Nat := none
  deriving Inhabited

def proofBodyAfterDecl (lSrc : String) (pm : PropDeclMeta) : String := Id.run do
  if pm.selEndLine == 0 then return ""
  let lines := (lSrc.splitOn "\n").toArray
  let startIdx := pm.selEndLine - 1
  if startIdx >= lines.size then return ""
  let firstLine := String.ofList (lines[startIdx]!.toList.drop pm.selEndCol)
  let limit := match pm.nextDeclLine? with
    | some nl => min lines.size (nl - 1)
    | none => lines.size
  let boundaryPrefixes := #[
    "end ", "theorem ", "lemma ", "def ", "structure ", "inductive ",
    "instance ", "axiom ", "opaque ", "private ", "protected ",
    "namespace ", "section ", "@[", "/--", "/-!"
  ]
  let mut parts : Array String := #[firstLine]
  let mut idx := startIdx + 1
  while idx < limit do
    let ln := lines[idx]!
    if idx + 1 > pm.endLine then
      if boundaryPrefixes.any (fun p => ln.startsWith p) then
        break
    parts := parts.push ln
    idx := idx + 1
  return String.intercalate "\n" parts.toList

def proofWordsFromBody (body : String) : String :=
  let a := Fidelity.chars body
  let s := (Fidelity.scan body).toOption.getD {}
  let b := Fidelity.blankBlocks a s.comments
  let r : Fidelity.Regex := ⟨(Fidelity.compileRX "^\\s*--\\s?(.*)$").toOption.getD .empty, 40⟩
  " ".intercalate ((Fidelity.findAll r b).toList.map (fun m => m.group b "1"))

private def checkHeathFidelity (tree : System.FilePath) (propNums heathNums : Array Nat)
    (propMetaMap : Std.HashMap Nat PropDeclMeta) (requireAll48 : Bool) : IO (Array String × Nat) := do
  let mut errs : Array String := #[]
  if propNums.isEmpty then
    return (#["no PropNN.lean files found in Elements/BookI"], 0)
  if propNums != heathNums then
    errs := errs.push s!"Book I Lean/Heath mismatch: lean={propNums.size}, heath={heathNums.size}"
  if requireAll48 then
    if propNums != expectedBookINums then
      errs := errs.push s!"expected 48 Book I propositions (1..48) in Elements/BookI, found {propNums.size}"
    if heathNums != expectedBookINums then
      errs := errs.push s!"expected 48 Book I Heath files (01..48) in heath/I, found {heathNums.size}"
  else if propNums.size > 1 && propNums.size != 48 then
    errs := errs.push s!"expected 48 Book I propositions, found {propNums.size}"

  let mut checked := 0
  for n in propNums do
    let nn := pad2 n
    let leanRel := s!"Elements/BookI/Prop{nn}.lean"
    let heathRel := s!"heath/I/{nn}.md"
    if !(← isRegularFile (tree / heathRel)) then continue
    checked := checked + 1
    match ← readBookIRaw tree leanRel, ← readBookIRaw tree heathRel with
    | .error e, _ => errs := errs.push e
    | _, .error e => errs := errs.push e
    | .ok lSrc, .ok hSrc =>
      match Fidelity.scan lSrc with
      | .error e => errs := errs.push s!"{leanRel}: {e}"
      | .ok _ =>
        let expectedMod := s!"Elements.BookI.Prop{nn}"
        let some pm := propMetaMap[n]?
          | do errs := errs.push s!"{leanRel}: missing probe metadata for Elements.BookI.Prop{n}"; continue
        if !pm.exists_ then
          errs := errs.push s!"{leanRel}: declaration Elements.BookI.Prop{n} not found in compiled environment"
          continue
        if pm.module != expectedMod then
          errs := errs.push s!"{leanRel}: Elements.BookI.Prop{n} declared in {pm.module}, expected {expectedMod}"
          continue
        let some doc := pm.doc?
          | do errs := errs.push s!"{leanRel}: Elements.BookI.Prop{n} missing docstring"; continue
        match parseHeathText hSrc with
        | .error e => errs := errs.push s!"{heathRel}: {e}"
        | .ok (enun, hProof) =>
          let docNorm := Fidelity.norm doc
          if docNorm != enun then
            let diff := Fidelity.difference docNorm enun
            errs := errs.push s!"I.{n} docstring differs from {heathRel}: {diff}"
          let body := proofBodyAfterDecl lSrc pm
          let wordsNorm := Fidelity.norm (proofWordsFromBody body)
          if wordsNorm != hProof then
            let diff := Fidelity.difference wordsNorm hProof
            errs := errs.push s!"I.{n} proof comments differ from {heathRel}: {diff}"
  return (errs, checked)

def isIdentStart (c : Char) : Bool :=
  let n := c.toNat
  c.isAlpha || c == '_' ||
  (0x391 ≤ n && n ≤ 0x3fb) || (0x1f00 ≤ n && n ≤ 0x1ffe) || (0x2100 ≤ n && n ≤ 0x214f)

def isIdentChar (c : Char) : Bool :=
  let n := c.toNat
  isIdentStart c || c.isDigit || c == '\'' || c == '!' || c == '?' ||
  (0x2080 ≤ n && n ≤ 0x209c) || (0x1d62 ≤ n && n ≤ 0x1d6a) || n == 0x2c7c

private def stripOneTrailingDot (s : String) : String :=
  if s.endsWith "." && s.length > 1 && !s.endsWith ".." then
    String.ofList s.toList.dropLast
  else s

private def parseGuillemetSegments (raw : String) : Option (Array String) := Id.run do
  let s := stripOneTrailingDot (trimStr raw)
  if s.isEmpty then return none
  let cs := s.toList.toArray
  let mut segs : Array String := #[]
  let mut i := 0
  while true do
    if i >= cs.size then return none
    if cs[i]! == '«' then
      i := i + 1
      let start := i
      while i < cs.size && cs[i]! != '»' do
        if cs[i]! == '«' || cs[i]! == '\n' || cs[i]! == '\r' then return none
        i := i + 1
      if i >= cs.size || i == start then return none
      segs := segs.push (String.ofList (cs.extract start i).toList)
      i := i + 1
    else
      if !isIdentStart cs[i]! then return none
      let start := i
      i := i + 1
      while i < cs.size && isIdentChar cs[i]! do i := i + 1
      segs := segs.push (String.ofList (cs.extract start i).toList)
    if i == cs.size then break
    else if cs[i]! == '.' then i := i + 1
    else return none
  return some segs

private def splitListOutsideGuillemets (s : String) : Array String := Id.run do
  let mut out : Array String := #[]
  let mut cur : Array Char := #[]
  let mut inGuillemet := false
  for c in s.toList do
    if c == '«' then
      inGuillemet := true
      cur := cur.push c
    else if c == '»' then
      inGuillemet := false
      cur := cur.push c
    else if !inGuillemet && (c == ',' || c == ';') then
      out := out.push (trimStr (String.ofList cur.toList))
      cur := #[]
    else
      cur := cur.push c
  out := out.push (trimStr (String.ofList cur.toList))
  return out

/-- A code span's text: outside guillemets each whitespace run is one space and the ends are trimmed. Inside `«...»`
    (from a `«` to the next `»`) the identifier's text is kept exactly as cited (step e14-r85, S5 r85 F4: no run of
    spaces is collapsed there, so `Elements.«a  b»` is never looked up as `Elements.«a b»`), except that a line ending,
    with the spaces, tabs and line endings that follow it, is one space: what a line ending inside a Markdown code span
    is (CommonMark 6.1 and 4.8), so a guillemet name wrapped onto the next line is still cited. -/
private def collapseWsTrim (s : String) : String := Id.run do
  let mut out : Array Char := #[]
  let mut inWs := false
  let mut started := false
  let mut inGuillemet := false
  let mut afterEol := false
  for c in s.toList do
    if inGuillemet then
      if c == '\n' || c == '\r' then
        if !afterEol then out := out.push ' '
        afterEol := true
      else if !(afterEol && (c == ' ' || c == '\t')) then
        out := out.push c
        afterEol := false
        if c == '»' then inGuillemet := false
    else if c.isWhitespace then
      if started then inWs := true
    else
      if inWs then out := out.push ' '
      out := out.push c
      inWs := false
      started := true
      if c == '«' then inGuillemet := true
  return String.ofList out.toList

def extractCitationIds (span : String) : Array (String × Array String) :=
  let s := collapseWsTrim span
  if s.isEmpty then #[]
  else match parseGuillemetSegments s with
    | some segs => #[(stripOneTrailingDot s, segs)]
    | none =>
      let parts := splitListOutsideGuillemets s
      if parts.size < 2 || parts.any (·.isEmpty) then #[]
      else
        let parsed := parts.filterMap fun p =>
          (parseGuillemetSegments p).map fun segs => (stripOneTrailingDot p, segs)
        if parsed.size == parts.size then parsed else #[]

def isFileNameSpan (s : String) : Bool :=
  endsWithAny s [".lean", ".json", ".md", ".svg", ".py", ".sh", ".toml", ".txt", ".lock", ".yml", ".bib", ".tsv"]

def isHexCommitHash (s : String) : Bool :=
  s.length >= 7 && s.length <= 40 && s.toList.all isHexLower && s.toList.any Char.isDigit

def leanBuiltins : List String :=
  ["by_contra", "rfl", "simp", "omega", "exact", "apply", "intro", "intros",
   "rcases", "obtain", "cases", "constructor", "left", "right", "have", "let",
   "show", "calc", "by", "fun", "match", "with", "where", "sorry", "Prop",
   "Type", "Sort", "decide", "contradiction", "absurd", "trivial", "triv"]

/-- Extract inline code spans across lines within the same paragraph (stopping on blank lines). -/
def extractCodeSpansMultiline (text : String) (isMd : Bool) : Array (Nat × Bool × String) := Id.run do
  let normText := text.replace "\r\n" "\n"
  let rawLines := normText.splitOn "\n"
  let mut lineIsReviewed : Array Bool := Array.mkEmpty rawLines.length
  for line in rawLines do
    lineIsReviewed := lineIsReviewed.push ((trimStr line).startsWith "| Reviewed |")
  let cleanText := if isMd then
      String.intercalate "\n" (Links.maskedLines normText).toList
    else
      normText
  let cs := cleanText.toList.toArray
  let lpos := Links.linePositions cs
  let mut out : Array (Nat × Bool × String) := #[]
  let mut i := 0
  while i < cs.size do
    if cs[i]! == '`' then
      let mut tickCount := 0
      while i + tickCount < cs.size && cs[i + tickCount]! == '`' do
        tickCount := tickCount + 1
      let start := i + tickCount
      let mut j := start
      let mut found := false
      while j + tickCount <= cs.size do
        if Links.isBlankLineBreak cs j then break
        if cs[j]! == '`' then
          let mut runLen := 0
          while j + runLen < cs.size && cs[j + runLen]! == '`' do
            runLen := runLen + 1
          if runLen == tickCount then
            found := true
            break
          else
            j := j + runLen
        else
          j := j + 1
      if found then
        let ln := if i < lpos.size then lpos[i]! else 1
        let rev := if isMd && ln > 0 && ln - 1 < lineIsReviewed.size then lineIsReviewed[ln - 1]! else false
        let spanText := collapseWsTrim (String.ofList (cs.extract start j).toList)
        out := out.push (ln, rev, spanText)
        i := j + tickCount
      else
        i := start
    else
      i := i + 1
  return out

private def escapeLeanStr (s : String) : String :=
  (s.replace "\\" "\\\\").replace "\"" "\\\""

-- Both probes use exactly this name projection. A live spelling always wins over
-- deprecated declarations contributing the same namespace or module prefix.
def envNameProbeLines (queriesPath : System.FilePath) : List String := [
    "  let namePrefixes := fun (s : String) => Id.run do",
    "    let mut acc := \"\"",
    "    let mut ps : Array String := #[]",
    "    for p in s.splitOn \".\" do",
    "      acc := if acc.isEmpty then p else acc ++ \".\" ++ p",
    "      ps := ps.push acc",
    "    return ps",
    "  let addSpelling := fun (st : Std.HashSet String × Std.HashMap String String) (s decl : String) (dep : Bool) =>",
    "    if dep then",
    "      let old := st.2.getD s decl",
    "      (st.1, st.2.insert s (if decl < old then decl else old))",
    "    else (st.1.insert s, st.2)",
    "  let mut nameState : Std.HashSet String × Std.HashMap String String := ({}, {})",
    -- As both probes did before T25: a toolchain module gives no spelling, and only a constant declared under
    -- `Elements` gives its own name, its dot-prefixes and its private user name (F4 review fix 04).
    "  for i in [:env.header.moduleNames.size] do",
    "    let mod := env.header.moduleNames[i]!",
    "    if [`Init, `Std, `Lean, `Lake].any (·.isPrefixOf mod) then continue",
    "    if h : i < env.header.moduleData.size then",
    "      for n in env.header.moduleData[i].constNames do",
    "        if !env.contains n then continue",
    "        let decl := n.toString",
    "        let dep := Linter.isDeprecated env n",
    "        let mut spellings := namePrefixes mod.toString",
    "        if (`Elements).isPrefixOf mod then",
    "          spellings := spellings ++ namePrefixes decl",
    "          if isPrivateName n then spellings := spellings ++ namePrefixes (privateToUserName n).toString",
    -- F4 review fix 05: a spelling that names a declaration is that declaration's alone; a namespace or module
    -- spelling a child gives is skipped when it is itself declared (a deprecated theorem's live matcher, eqns, ...)
    "        for s in spellings do",
    "          if s != decl && env.contains ((s.splitOn \".\").foldl Name.str Name.anonymous) then continue",
    "          nameState := addSpelling nameState s decl dep",
    s!"  let qRaw ← IO.FS.readFile \"{escapeLeanStr queriesPath.toString}\"",
    "  for line in qRaw.splitOn \"\\n\" do",
    "    if line.isEmpty then continue",
    "    match line.splitOn \"\\t\" with",
    "    | key :: segs =>",
    -- Step e14-r90 (S5 r90 F3): a first segment `_root_` (`_root_.X` or `«_root_».X`, one Name in Lean) is absolute
    -- qualification, not part of the name: the query is the full name `X`, still recorded under its cited key.
    "      let segs := if segs.length > 1 && segs.head? == some \"_root_\" then segs.tail else segs",
    "      if !segs.isEmpty then",
    "        let nm := segs.foldl Name.str Name.anonymous",
    "        if env.contains nm then nameState := addSpelling nameState key nm.toString (Linter.isDeprecated env nm)",
    "    | [] => pure ()",
    "  let nameSet := nameState.1",
    "  let deprecatedNames := (nameState.2.toArray.filter (fun p => !nameSet.contains p.1)).qsort (fun a b => a.1 < b.1)"
  ]

private def mkEnvAndPropsWalkerSource (modules : Array String) (queriesPath outPath : System.FilePath) (propNums : Array Nat) : String :=
  let propListStr := "[" ++ String.intercalate ", " (propNums.toList.map toString) ++ "]"
  String.intercalate "\n" (["import Lean"] ++ (modules.toList.map fun m => s!"import {m}") ++ [
    "open Lean in",
    "#eval show MetaM Unit from do",
    "  let env ← getEnv"
  ] ++ envNameProbeLines queriesPath ++ [
    "  let mut propObjs : Array Json := #[]",
    s!"  for n in ({propListStr} : List Nat) do",
    "    let fullName := Name.mkStr3 \"Elements\" \"BookI\" s!\"Prop{n}\"",
    "    let mut fields : List (String × Json) := [(\"num\", Json.num n)]",
    "    match env.find? fullName, env.getModuleIdxFor? fullName with",
    "    | some _, some idx =>",
    "      let mod := env.header.moduleNames[idx.toNat]!",
    "      fields := fields ++ [(\"exists\", Json.bool true), (\"module\", Json.str mod.toString)]",
    "      if let some d ← findDocString? env fullName then",
    "        fields := fields ++ [(\"doc\", Json.str d)]",
    "      if let some r ← findDeclarationRanges? fullName then",
    "        let endLn := r.range.endPos.line",
    "        fields := fields ++ [(\"sel_end_line\", Json.num r.selectionRange.endPos.line),",
    "          (\"sel_end_col\", Json.num r.selectionRange.endPos.column), (\"end_line\", Json.num endLn)]",
    "        let mut nextLine? : Option Nat := none",
    "        if h : idx.toNat < env.header.moduleData.size then",
    "          for mName in env.header.moduleData[idx.toNat].constNames do",
    "            if mName != fullName then",
    "              if let some mr ← findDeclarationRanges? mName then",
    "                let st := mr.range.pos.line",
    "                if st > endLn then",
    "                  nextLine? := match nextLine? with",
    "                    | some cur => some (min cur st)",
    "                    | none => some st",
    "        if let some nl := nextLine? then",
    "          fields := fields ++ [(\"next_decl_line\", Json.num nl)]",
    "    | _, _ =>",
    "      fields := fields ++ [(\"exists\", Json.bool false)]",
    "    propObjs := propObjs.push (Json.mkObj fields)",
    "  let out := Json.mkObj [",
    "    (\"names\", Json.arr ((nameSet.toArray.qsort (· < ·)).map Json.str)),",
    "    (\"deprecated\", Json.mkObj (deprecatedNames.toList.map fun (k, v) => (k, Json.str v))),",
    "    (\"props\", Json.arr propObjs)",
    "  ]",
    s!"  IO.FS.writeFile \"{escapeLeanStr outPath.toString}\" (out.compress ++ \"\\n\")"
  ])

def collectEnvAndProps (tree work : System.FilePath)
    (queries : Array (String × Array String)) (propNums : Array Nat)
    (timeoutMs? : Option Nat := none) (stepTimeouts : StepTimeouts := {}) :
    IO (Except String (Std.HashSet String × Std.HashMap String String × Std.HashMap Nat PropDeclMeta)) := do
  if ← workOverlapsTree tree work then
    return .error s!"work directory overlaps source tree: {work}"
  syncTreeToWork tree work checkerRootSkipDirs true
  let targets ← match ← discoverShippedTargets work with
    | .ok ts => pure ts
    | .error e => return .error e
  let lake ← resolveTool "lake"
  let env ← cleanToolEnv
  let buildLimit ← resolveStepTimeoutMs "build" timeoutMs? stepTimeouts
  let bRes ← runProcTimed lake (#["build"] ++ targets.buildModules) (some work) env (some buildLimit)
  if bRes.timedOut then
    return .error "timeout:build: lake build exceeded time limit while collecting environment"
  if bRes.exitCode != 0 then
    return .error s!"lake build failed while collecting environment:\n{bRes.stdout}\n{bRes.stderr}"

  IO.FS.createDirAll work
  let resolvedWork ← IO.FS.realPath work
  let resolvedQueries := resolvedWork / ".v1-env-queries.txt"
  let resolvedOut := resolvedWork / ".v1-env-probe.json"
  let resolvedProbe := resolvedWork / ".v1-env-walk.lean"
  let queryLines := queries.toList.map fun (key, segs) =>
    String.intercalate "\t" (key :: segs.toList)
  IO.FS.writeFile resolvedQueries (String.intercalate "\n" queryLines ++ "\n")
  IO.FS.writeFile resolvedProbe (mkEnvAndPropsWalkerSource targets.buildModules resolvedQueries resolvedOut propNums)
  let walkLimit ← resolveStepTimeoutMs "env_audit" timeoutMs? stepTimeouts
  let wRes ← runProcTimed lake #["env", "lean", resolvedProbe.toString] (some work) env (some walkLimit)
  let outRes ← if !wRes.timedOut && wRes.exitCode == 0 then readUtf8File resolvedOut else pure (.error "")
  for tmp in #[resolvedProbe, resolvedQueries, resolvedOut] do
    try IO.FS.removeFile tmp catch _ => pure ()
  if wRes.timedOut then
    return .error "timeout:env_audit: environment walk exceeded time limit"
  if wRes.exitCode != 0 then
    return .error s!"environment walk failed:\n{wRes.stdout}\n{wRes.stderr}"
  let outTxt ← match outRes with
    | .ok s => pure s
    | .error e => return .error s!"cannot read environment probe output: {e}"
  let doc ← match parseJsonStr outTxt with
    | .ok v => pure v
    | .error e => return .error s!"environment probe JSON error: {e}"
  let mut set : Std.HashSet String := {}
  let mut deprecated : Std.HashMap String String := {}
  if let some namesArr := valField? doc "names" >>= valList? then
    for nv in namesArr do
      if let some s := valStr? nv then
        set := set.insert s
  if let some pairs := valField? doc "deprecated" >>= valDict? then
    for (k, v) in pairs do
      if let some s := valStr? v then deprecated := deprecated.insert k s
  let mut propMap : Std.HashMap Nat PropDeclMeta := {}
  if let some propsArr := valField? doc "props" >>= valList? then
    for pv in propsArr do
      let some num := (valField? pv "num" >>= Base.Value.integer?).map Int.toNat | continue
      let exists_ := (valField? pv "exists") == some (.bool true)
      let module := (valFieldStr? pv "module").getD ""
      let doc? := valFieldStr? pv "doc"
      let selEndLine := ((valField? pv "sel_end_line" >>= Base.Value.integer?).map Int.toNat).getD 0
      let selEndCol := ((valField? pv "sel_end_col" >>= Base.Value.integer?).map Int.toNat).getD 0
      let endLine := ((valField? pv "end_line" >>= Base.Value.integer?).map Int.toNat).getD 0
      let nextDeclLine? := (valField? pv "next_decl_line" >>= Base.Value.integer?).map Int.toNat
      propMap := propMap.insert num { exists_, module, doc?, selEndLine, selEndCol, endLine, nextDeclLine? }
  return .ok (set, deprecated, propMap)

/-- Step e14-r90 (S5 r90 F3): a cited name that begins `_root_.` (or `«_root_».`, the same Name to Lean) is absolutely
    qualified: the rest, a full name, never taken relative to a namespace. Any other name: `none`. -/
def absoluteRest? (name : String) : Option String :=
  let rest? :=
    if name.startsWith "_root_." then some (String.ofList (name.toList.drop 7))
    else if name.startsWith "«_root_»." then some (String.ofList (name.toList.drop 9))
    else none
  rest?.filter (!·.isEmpty)

/-- Whether a cited name resolves: as written, else under one of `extraNs`. An absolute name (`absoluteRest?`) resolves
    as written (the probes record its full name's query under it) or as its full name, never under `extraNs`; it is
    still checked and keyed as cited. -/
def resolveInEnv (envNames : Std.HashSet String) (extraNs : Array String) (name : String) : Bool :=
  match absoluteRest? name with
  | some rest => envNames.contains name || envNames.contains rest
  | none =>
    if envNames.contains name then true
    else extraNs.any fun ns => envNames.contains (ns ++ "." ++ name)

inductive EnvNameClass where
  | live
  | deprecatedOnly (declaration : String)
  | unresolved
  deriving Repr, BEq

def classifyInEnv (envNames : Std.HashSet String) (deprecated : Std.HashMap String String)
    (extraNs : Array String) (name : String) : EnvNameClass := Id.run do
  if resolveInEnv envNames extraNs name then return .live
  let spellings := match absoluteRest? name with
    | some rest => #[name, rest]
    | none => #[name] ++ extraNs.map (fun ns => ns ++ "." ++ name)
  let decls := spellings.filterMap (fun s => deprecated[s]?)
  if let some d := (decls.qsort (· < ·))[0]? then return .deprecatedOnly d
  return .unresolved

/-- Shared book-aware Markdown namespace resolution used by both `v1 agree` and `v1 chain` (K1). -/
def bookExtraNsForMdRel (rel : String) : Array String := Id.run do
  let base : Array String := #["Elements", "Elements.Tacit"]
  if rel.startsWith "book/II/" || rel.startsWith "mishnah/II/" || rel.startsWith "reading/II/" ||
     rel == "mishnah/intro/II.md" || rel.startsWith "mishnah/intro/II/" then
    let mut ns := base.push "Elements.BookII"
    let segs := rel.splitOn "/"
    if segs.length == 3 then
      if let some n := propNumFromName "" ".md" segs[2]! then
        ns := ns.push s!"Elements.BookII.Prop{n}"
    return ns
  else if rel.startsWith "book/III/" || rel.startsWith "mishnah/III/" || rel.startsWith "reading/III/" ||
          rel == "mishnah/intro/III.md" || rel.startsWith "mishnah/intro/III/" then
    let mut ns := base.push "Elements.BookIII"
    let segs := rel.splitOn "/"
    if segs.length == 3 then
      if let some n := propNumFromName "" ".md" segs[2]! then
        ns := ns.push s!"Elements.BookIII.Prop{n}"
    return ns
  else
    let mut ns := base.push "Elements.BookI"
    let segs := rel.splitOn "/"
    if segs.length == 3 && (rel.startsWith "book/I/" || rel.startsWith "mishnah/I/" || rel.startsWith "reading/I/") then
      if let some n := propNumFromName "" ".md" segs[2]! then
        ns := ns.push s!"Elements.BookI.Prop{n}"
    return ns

def isBookIMdRel (rel : String) : Bool :=
  rel.startsWith "book/I/" || rel.startsWith "heath/I/" ||
  rel.startsWith "mishnah/I/" || rel.startsWith "reading/I/" ||
  rel == "mishnah/intro/I.md"

def isLaterBookMdRel (rel : String) : Bool :=
  match rel.splitOn "/" with
  | dir :: bk :: rest =>
    if dir == "book" || dir == "heath" || dir == "mishnah" || dir == "reading" then
      if dir == "mishnah" && bk == "intro" then
        match rest with
        | [f] => f != "I.md"
        | seg :: _ => seg != "I"
        | [] => false
      else bk != "I"
    else false
  | _ => false

def collectCodeTokensAndOpens (codeText : String) : Std.HashSet String × Array String := Id.run do
  let mut tokens : Std.HashSet String := {}
  let mut opens : Array String := #[]
  let mut cur : List Char := []
  for c in codeText.toList do
    if isIdentChar c then cur := c :: cur
    else
      if !cur.isEmpty then
        tokens := tokens.insert (String.ofList cur.reverse)
        cur := []
  if !cur.isEmpty then tokens := tokens.insert (String.ofList cur.reverse)
  let mut nsStack : Array String := #[]
  for rawLine in codeText.splitOn "\n" do
    let ws := (rawLine.splitOn " ").map trimStr |>.filter (!·.isEmpty)
    match ws with
    | "namespace" :: n :: _ =>
      nsStack := nsStack.push n
      let full := String.intercalate "." nsStack.toList
      opens := opens.push n |>.push full |>.push ("Elements." ++ full) |>.push ("Elements.BookI." ++ n)
    | "end" :: n :: _ =>
      if nsStack.back? == some n then nsStack := nsStack.pop
    | "open" :: rest =>
      for r in rest do
        if r != "in" && !r.startsWith "(" && !r.startsWith "[" then
          opens := opens.push r |>.push ("Elements." ++ r) |>.push ("Elements.BookI." ++ r)
    | _ => pure ()
  return (tokens, opens)

structure NameCheck where
  rel : String
  lineNo : Nat
  id : String
  extraNs : Array String
  allowShortLocal : Bool

def gatherNameChecks (tree : System.FilePath) :
    IO (Array String × Array NameCheck × Std.HashMap String (Array String)) := do
  let mut errs : Array String := #[]
  let mut checks : Array NameCheck := #[]
  let mut queryMap : Std.HashMap String (Array String) := {}

  let addQuery := fun (qm : Std.HashMap String (Array String)) (key : String) (segs : Array String) =>
    if qm.contains key then qm else qm.insert key segs

  -- 1. Gather checks recursively from all book/I/**/*.md pages
  let bookDir := tree / "book/I"
  if !(← checkedTreeDir tree "book/I") then
    return (#["missing book/I"], #[], {})
  let pageFiles := (← walkRegularFiles bookDir defaultSkipDirs).filter (·.endsWith ".md")
  for fn in pageFiles do
    let rel := s!"book/I/{fn}"
    match ← readTreeUtf8 tree rel with
    | .error e => errs := errs.push e
    | .ok text =>
      let extraNs := bookExtraNsForMdRel rel
      for (lineNo, isReviewed, span) in extractCodeSpansMultiline text true do
        for (id, segs) in extractCitationIds span do
          if isFileNameSpan id || leanBuiltins.contains id then continue
          if isReviewed && isHexCommitHash id then continue
          queryMap := addQuery queryMap id segs
          for ns in extraNs do
            let nsSegs := (ns.splitOn ".").toArray ++ segs
            queryMap := addQuery queryMap (ns ++ "." ++ id) nsSegs
          checks := checks.push {rel, lineNo, id, extraNs, allowShortLocal := false}

  -- 2. Gather checks recursively from all Elements/BookI/**/*.lean comments
  let leanDir := tree / "Elements/BookI"
  if !(← checkedTreeDir tree "Elements/BookI") then
    return (errs.push "Elements/BookI: missing or unsafe directory", checks, queryMap)
  let leanFiles := (← walkRegularFiles leanDir defaultSkipDirs).filter (·.endsWith ".lean")
  for fn in leanFiles do
    let rel := s!"Elements/BookI/{fn}"
    match ← readBookIRaw tree rel with
    | .error e => errs := errs.push e
    | .ok src =>
      match Fidelity.scan src with
      | .error e => errs := errs.push s!"{rel}: {e}"
      | .ok sc =>
        let chars := Fidelity.chars src
        let codeStr := String.ofList sc.code.toList
        let (codeTokens, fileOpens) := collectCodeTokensAndOpens codeStr
        let mut extraNs := #["Elements", "Elements.BookI", "Elements.Tacit"] ++ fileOpens
        if !fn.contains '/' then
          if let some n := propNumFromName "Prop" ".lean" fn then
            extraNs := extraNs.push s!"Elements.BookI.Prop{n}"
        for (i, j) in sc.comments do
          let cText := Fidelity.slice chars i j
          let baseLine := Fidelity.lineAt chars i
          for (offLine, _, span) in extractCodeSpansMultiline cText false do
            let lineNo := baseLine + offLine - 1
            for (id, segs) in extractCitationIds span do
              if isFileNameSpan id || leanBuiltins.contains id then continue
              queryMap := addQuery queryMap id segs
              for ns in extraNs do
                let nsSegs := (ns.splitOn ".").toArray ++ segs
                queryMap := addQuery queryMap (ns ++ "." ++ id) nsSegs
              let isShortLowerLocal := !id.contains '.' && !id.contains '_' &&
                !id.startsWith "«" && id.toList.head!.isLower && codeTokens.contains id
              checks := checks.push {rel, lineNo, id, extraNs, allowShortLocal := isShortLowerLocal}
  return (errs, checks, queryMap)

private def linksFailure (e : IO.Error) : Links.ReadFailure :=
  match e with
  | .noFileOrDirectory .. => .missing
  | .permissionDenied .. => .permission
  | .inappropriateType _ code _ =>
    if code == 21 then .isDirectory else if code == 20 then .notDirectory else .os
  | _ => .os

private def linkTreeRel (root path : String) : IO String := do
  if path == root then return ""
  let pre := if root == "/" then "/" else root ++ "/"
  if !path.startsWith pre then throw (IO.userError "link leaves selected tree")
  return String.ofList (path.toList.drop pre.length)

private def linksReadBytes (root path : String) : IO (Except Links.ReadFailure ByteArray) := do
  if path.contains '\x00' then return .error .value
  try return .ok (← readTreeBytes root (← linkTreeRel root path))
  catch e => return .error (linksFailure e)

private def linksStat (root path : String) : IO (Except Links.ReadFailure Links.Metadata) := do
  if path.contains '\x00' then return .ok {present := false}
  try
    let p ← checkedTreePath root (← linkTreeRel root path)
    let m ← p.symlinkMetadata
    let kind : Links.FileKind := match m.type with
      | .dir => .directory
      | .file => .regular
      | .symlink => .symlink
      | .other => .other
    return .ok {kind}
  catch e =>
    match e with
    | .noFileOrDirectory .. => return .ok {present := false}
    | .inappropriateType _ 20 _ => return .ok {present := false}
    | _ => return .error (linksFailure e)

private def linksListing (root path : String) : IO (Except Links.ReadFailure (Array String)) := do
  try
    let p ← checkedTreePath root (← linkTreeRel root path)
    return .ok (sortStrs ((← p.readDir).map (·.fileName)))
  catch e => return .error (linksFailure e)

private def linksSupply (root : String) (facts : Links.Facts) (req : Links.Request) : IO Links.Facts := do
  match req with
  | .source index path => return {facts with sources := facts.sources.insert index (← linksReadBytes root path)}
  | .markdown path => return {facts with markdown := facts.markdown.insert path (← linksReadBytes root path)}
  | .raw path => return {facts with raw := facts.raw.insert path (← linksReadBytes root path)}
  | .stat path => return {facts with metadata := facts.metadata.insert path (← linksStat root path)}
  | .listing path => return {facts with listings := facts.listings.insert path (← linksListing root path)}

structure BookILinkFinding where
  stableKey : String
  msg : String
  deriving Repr, BEq, Inhabited

private def linkProblemIdentity (root : String) (p : Links.Problem) : String :=
  match p with
  | .lineRange path anchor _ => s!"#{anchor}: line out of range in {Links.display root path}"
  | .markdownAnchor path anchor _ => s!"no heading or anchor #{anchor} in {Links.display root path}"
  | _ => Links.problemText root p

private partial def driveLinksStructured (snap : Links.Snapshot) : IO (Array BookILinkFinding × Nat × Nat) := do
  let r := Links.check snap
  match r.outcome with
  | .pending req =>
    let facts ← linksSupply snap.root snap.facts req
    driveLinksStructured {snap with facts, progress := r.progress}
  | .clean => return (#[], r.checked, r.sourceCount)
  | .broken =>
    let errs := r.findings.map fun f =>
      let src := Links.display snap.root f.source
      let prob := Links.problemText snap.root f.problem
      { stableKey := s!"{src}:{f.target}:{linkProblemIdentity snap.root f.problem}", msg := s!"{src}:{f.line}: {f.target}: {prob}" }
    return (errs, r.checked, r.sourceCount)
  | .inputError f =>
    return (#[{ stableKey := s!"input_error:{f.className}", msg := s!"links input error: {f.className}" }], r.checked, r.sourceCount)

private def isAllowedBookILinkMdRel (rel : String) : Bool :=
  rel.endsWith ".md" && !isLaterBookMdRel rel && !rel.startsWith "v1/"

/-- Manifested release Markdown sources, with the same Book I exclusions in every caller. -/
def bookIManifestMdRels (tree : System.FilePath) : IO (Except String (Array String)) := do
  let path := tree / "MANIFEST.tsv"
  if !(← isRegularFile path) then return .ok #[]
  let .ok txt ← readTreeUtf8 tree "MANIFEST.tsv" | return .error "cannot read MANIFEST.tsv"
  let lines := splitNonEmptyLines txt
  if lines.isEmpty || lines[0]! != "path\tsha256" then
    return .error "MANIFEST.tsv: missing path/sha256 header"
  let mut rels : Array String := #[]
  for line in lines.extract 1 lines.size do
    match line.splitOn "\t" with
    | [rawRel, digest] =>
      if digest.isEmpty then return .error "MANIFEST.tsv: missing digest"
      let .ok rel := canonTreeRelPath rawRel
        | return .error "MANIFEST.tsv: invalid relative path"
      if isAllowedBookILinkMdRel rel && !rels.contains rel then rels := rels.push rel
    | _ => return .error "MANIFEST.tsv: expected path and digest"
  return .ok rels

def checkBookILinksStructured (tree : System.FilePath)
    (allowedRels? : Option (Array String) := none) : IO (Array BookILinkFinding × Nat × Nat) := do
  let rootReal ← try IO.FS.realPath tree catch _ => pure tree
  let rootStr := Links.normalize rootReal.toString
  let mut rels : Array String := #[]
  let mut seen : Std.HashSet String := {}
  let addRel := fun (acc : Array String) (s : Std.HashSet String) (rel : String) =>
    if isAllowedBookILinkMdRel rel && !s.contains rel then (acc.push rel, s.insert rel)
    else (acc, s)
  match allowedRels? with
  | some allowed =>
    for rawRel in allowed do
      if let .ok rel := canonTreeRelPath rawRel then
        if isAllowedBookILinkMdRel rel then
          let (rels', seen') := addRel rels seen rel
          rels := rels'; seen := seen'
  | none =>
    for dir in #["book/I", "heath/I", "mishnah/I", "reading/I"] do
      if ← checkedTreeDir tree dir then
        for sub in ← walkRegularFiles (tree / dir) defaultSkipDirs do
          let rel := s!"{dir}/{sub}"
          let (rels', seen') := addRel rels seen rel
          rels := rels'; seen := seen'
    if (← checkedTreeDir tree "mishnah/intro") &&
        (← isRegularFile (tree / "mishnah/intro/I.md")) then
      let (rels', seen') := addRel rels seen "mishnah/intro/I.md"
      rels := rels'; seen := seen'
  -- Merge manifest sources even when chain supplied charter-owned sources.
  match ← bookIManifestMdRels tree with
  | .error err =>
    return (#[{ stableKey := "input_error:manifest", msg := err }], 0, 0)
  | .ok manifested =>
    for rel in manifested do
      let (rels', seen') := addRel rels seen rel
      rels := rels'; seen := seen'
  let sources := Links.sortedPaths (rels.map (Links.appendPath rootStr))
  if sources.isEmpty then
    return (#[{ stableKey := "no_md_files", msg := "no Book I Markdown files for links" }], 0, 0)
  driveLinksStructured {root := rootStr, sources}

def checkBookILinks (tree : System.FilePath) : IO (Array String × Nat × Nat) := do
  let (fs, chk, cnt) ← checkBookILinksStructured tree
  return (fs.map (·.msg), chk, cnt)

def checkUnitsOwnership (tree : System.FilePath) (requireAll48 : Bool) : IO (Array String × Nat) := do
  let text ← match ← readTreeUtf8 tree "units/units.json" with
    | .ok s => pure s
    | .error e => return (#[e], 0)
  let jv ← match Verify.JValue.parse text with
    | .ok j => pure j
    | .error e => return (#[s!"units/units.json: {e}"], 0)
  let g ← match Verify.Graph.parse jv with
    | .ok g => pure g
    | .error e => return (#[s!"units/units.json: {e}"], 0)

  let mut errs : Array String := #[]
  let mut targets : Array String := #[]
  let mut propPages : Array Nat := #[]
  let mut propLeans : Array Nat := #[]

  let addSubdirTargets := fun (dirPrefix ext : String) => do
    let d := tree / dirPrefix
    let mut found : Array String := #[]
    if ← checkedTreeDir tree dirPrefix then
      for sub in ← walkRegularFiles d defaultSkipDirs do
        if sub.endsWith ext then
          found := found.push s!"{dirPrefix}/{sub}"
    pure found

  for rel in ← addSubdirTargets "book/I" ".md" do
    targets := targets.push rel
    let fn := String.ofList (rel.toList.drop 7) -- after "book/I/"
    if !fn.contains '/' then
      if let some n := propNumFromName "" ".md" fn then
        propPages := propPages.push n

  for rel in ← addSubdirTargets "Elements/BookI" ".lean" do
    targets := targets.push rel
    let fn := String.ofList (rel.toList.drop 15) -- after "Elements/BookI/"
    if !fn.contains '/' then
      if let some n := propNumFromName "Prop" ".lean" fn then
        propLeans := propLeans.push n

  for (dirPrefix, ext) in #[
    ("heath/I", ".md"), ("mishnah/I", ".md"), ("reading/I", ".md"),
    ("review/I", ".toml"), ("figures/I", ".svg")
  ] do
    for rel in ← addSubdirTargets dirPrefix ext do
      targets := targets.push rel

  if (← checkedTreeDir tree "mishnah/intro") &&
      (← isRegularFile (tree / "mishnah/intro/I.md")) then
    targets := targets.push "mishnah/intro/I.md"

  targets := sortStrs targets
  propPages := propPages.qsort (· < ·)
  propLeans := propLeans.qsort (· < ·)
  if propPages != propLeans then
    errs := errs.push s!"Book I pages/Lean proposition count mismatch: pages={propPages.size}, lean={propLeans.size}"
  if requireAll48 then
    if propPages != expectedBookINums then
      errs := errs.push s!"expected 48 Book I pages (01..48) in book/I, found {propPages.size}"
    if propLeans != expectedBookINums then
      errs := errs.push s!"expected 48 Book I Lean files (Prop01..Prop48) in Elements/BookI, found {propLeans.size}"
  for page in #["book/I/front.md", "book/I/index.md"] do
    if !targets.contains page then
      errs := errs.push s!"missing Book I page: {page}"

  let mut unitIds : Std.HashSet String := {}
  let mut manifestProps : Array Nat := #[]
  for u in g.units do
    if unitIds.contains u.id then
      errs := errs.push s!"units/units.json: duplicate unit id {u.id}"
    unitIds := unitIds.insert u.id
    if u.kind == "proposition" && u.short.startsWith "I." then
      if let some n := (String.ofList (u.short.toList.drop 2)).toNat? then
        if 1 <= n && n <= 48 then
          if manifestProps.contains n then
            errs := errs.push s!"units/units.json: duplicate proposition unit {u.short}"
          else
            manifestProps := manifestProps.push n
  manifestProps := manifestProps.qsort (· < ·)
  if requireAll48 && manifestProps != expectedBookINums then
    errs := errs.push s!"units/units.json: expected 48 Book I proposition units (I.1..I.48), found {manifestProps.size}"
  if manifestProps != propLeans then
    errs := errs.push s!"units/units.json: proposition units ({manifestProps.size}) != Elements/BookI/Prop*.lean ({propLeans.size})"
  if manifestProps != propPages then
    errs := errs.push s!"units/units.json: proposition units ({manifestProps.size}) != book/I/NN.md ({propPages.size})"

  for rel in targets do
    let owners := g.units.filter (·.claims rel) |>.map (·.id)
    if owners.size == 0 then
      errs := errs.push s!"units/units.json: {rel} is owned by 0 units"
    else if owners.size > 1 then
      errs := errs.push s!"units/units.json: {rel} is owned by {owners.size} units ({String.intercalate ", " owners.toList})"
    if rel.startsWith "book/I/" then
      match g.viewUnit rel with
      | .error e => errs := errs.push s!"units/units.json views error for {rel}: {e}"
      | .ok none => errs := errs.push s!"units/units.json: {rel} matches no view rule"
      | .ok (some uid) =>
        if !unitIds.contains uid then
          errs := errs.push s!"units/units.json: view rule for {rel} targets missing unit {uid}"
  return (errs, targets.size)

private def agreeTreeImpl (tree : System.FilePath) (workDir? : Option System.FilePath)
    (requireAll48 : Bool) (timeoutMs? : Option Nat := none) (stepTimeouts : StepTimeouts := {}) :
    IO (Outcome × String) := do
  if !(← isPathDir tree) then
    return (.badInput, s!"not a directory: {tree}")
  for req in #["heath/I", "Elements/BookI", "book/I"] do
    if !(← isPathDir (tree / req)) then
      return (.badInput, s!"missing {req} in {tree}")
  if !(← isRegularFile (tree / "units/units.json")) then
    return (.badInput, s!"missing units/units.json in {tree}")
  let hasLake := (← isRegularFile (tree / "lakefile.toml")) || (← isRegularFile (tree / "lakefile.lean"))
  if !hasLake || !(← isRegularFile (tree / "Elements.lean")) then
    return (.badInput, s!"missing lakefile or Elements.lean in {tree}")
  let work ← match workDir? with
    | some d => pure d
    | none => defaultWorkDir tree

  let mut propNums : Array Nat := #[]
  for entry in ← (tree / "Elements/BookI").readDir do
    if let some n := propNumFromName "Prop" ".lean" entry.fileName then
      propNums := propNums.push n
  let mut heathNums : Array Nat := #[]
  for entry in ← (tree / "heath/I").readDir do
    if let some n := propNumFromName "" ".md" entry.fileName then
      heathNums := heathNums.push n
  propNums := propNums.qsort (· < ·)
  heathNums := heathNums.qsort (· < ·)

  let (gatherErrs, checks, queryMap) ← gatherNameChecks tree
  let mut envNames : Std.HashSet String := {}
  let mut deprecatedNames : Std.HashMap String String := {}
  let mut propMetaMap : Std.HashMap Nat PropDeclMeta := {}
  let mut buildErrs : Array String := #[]
  match ← collectEnvAndProps tree work queryMap.toArray propNums timeoutMs? stepTimeouts with
  | .ok (ns, ds, pm) =>
    envNames := ns
    deprecatedNames := ds
    propMetaMap := pm
  | .error e =>
    if e.startsWith "timeout:build:" then
      return (.timeout "build", s!"unchecked: timeout ({e})")
    if e.startsWith "timeout:env_audit:" then
      return (.timeout "env_audit", s!"unchecked: timeout ({e})")
    buildErrs := buildErrs.push e

  let (fidErrs, fidCount) ← if buildErrs.isEmpty then
      checkHeathFidelity tree propNums heathNums propMetaMap requireAll48
    else pure (buildErrs, 0)

  let mut nameErrs := gatherErrs
  if buildErrs.isEmpty then
    for c in checks do
      match classifyInEnv envNames deprecatedNames c.extraNs c.id with
      | .live => pure ()
      | .deprecatedOnly decl =>
        nameErrs := nameErrs.push s!"{c.rel}:{c.lineNo}: Lean name `{c.id}` resolves only to deprecated {decl}"
      | .unresolved =>
        if !c.allowShortLocal then
          nameErrs := nameErrs.push s!"{c.rel}:{c.lineNo}: unresolved Lean name `{c.id}`"
  else
    nameErrs := nameErrs ++ buildErrs

  let (linkErrs, linkCount, linkFiles) ← checkBookILinks tree
  let (unitErrs, unitFiles) ← checkUnitsOwnership tree requireAll48

  let allErrs := fidErrs ++ nameErrs ++ linkErrs ++ unitErrs
  for e in allErrs do eprintln e
  if allErrs.isEmpty then
    return (.pass, s!"fidelity={fidCount} props, names={checks.size} resolved, links={linkCount}/{linkFiles} files, units={unitFiles} Book I files once")
  else
    return (.fail, s!"fidelity={fidErrs.size}, names={nameErrs.size}, links={linkErrs.size}, units={unitErrs.size} errors")

def agreeTree (tree : System.FilePath) (workDir? : Option System.FilePath := none) :
    IO (Outcome × String) :=
  agreeTreeImpl tree workDir? true

/-- Explicit test-only helper for single-proposition unit fixtures; never exposed via CLI or `tag`. -/
def agreeTreeSinglePropFixture (tree : System.FilePath) (workDir? : Option System.FilePath := none) :
    IO (Outcome × String) :=
  agreeTreeImpl tree workDir? false

def runAgree (args : List String) : IO UInt32 := do
  let mut tree? : Option System.FilePath := none
  let mut work? : Option System.FilePath := none
  let mut rest := args
  while !rest.isEmpty do
    match rest with
    | "--work" :: d :: xs => work? := some d; rest := xs
    | a :: xs =>
      if a.startsWith "-" || tree?.isSome then
        return ← printSummary "agree" .badInput s!"unexpected argument: {a}"
      tree? := some a
      rest := xs
    | [] => break
  let some tree := tree?
    | return ← printSummary "agree" .badInput "usage: v1 agree TREE [--work DIR]"
  let (o, detail) ← agreeTree tree work?
  printSummary "agree" o detail

end V1
