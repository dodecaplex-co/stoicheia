import V1.Controls.Core
import V1.Controls.Shared.BuildInputs
import V1.Controls.Adapt
import V1.Controls.Shared.TreeInputs
import Fidelity.Scan
import V1.Cut

namespace V1.Controls.B91
open V1 V1.Chain V1.Controls

private def fail (key msg : String) : CoreOut := .ofFindings #[{key, msg}]

-- Hash before joining: a colon belongs to this identity, never to a new segment.
private def keyAnchor (raw : String) : String :=
  if raw.contains ':' || (anchorForm? raw).isNone then hashAnchor raw else raw

private def failAt (cause : String) (anchors : List String) (msg : String) : CoreOut :=
  fail (mkKey cause (anchors.map keyAnchor)) (String.intercalate ":" anchors ++ ": " ++ msg)
private def valBool? : Base.Value → Option Bool
  | .bool b => some b | _ => none
private def valNat? : Base.Value → Option Nat
  | .int n => if n < 0 then none else some n.toNat | _ => none

private def sha (s : String) : String := Base.Sha256.digest s.toUTF8
private def validPath (s : String) : Bool := !s.isEmpty && !(System.FilePath.mk s).isAbsolute && !s.contains '\\' && (s.splitOn "/").all (fun x => !x.isEmpty && x != "." && x != "..")
private def checked (root : System.FilePath) (rel anchor : String) : IO (Except Finding String) := do
  let context := anchor ++ ": "
  let anchor := keyAnchor anchor
  try
    let m ← (root / rel).symlinkMetadata
    if m.type != .file then return .error (inputUnreadable anchor (context ++ "expected regular UTF-8 input"))
  catch e =>
    match e with
    | .noFileOrDirectory .. => return .error (inputMissing anchor (context ++ "required input absent"))
    | _ => return .error (inputUnreadable anchor (context ++ "cannot inspect input"))
  match ← readUtf8File (root / rel) with
  | .error _ => return .error (inputUnreadable anchor (context ++ "cannot read input"))
  | .ok s =>
    if (trimStr s).isEmpty then return .error (inputEmpty anchor (context ++ "empty input"))
    return .ok s

/-- review-b1 B91-01: the checker is the running installation (`IO.appPath`, `v1/.lake/build/bin/<exe>`), never the
    working directory: a tree judged from its own root holds `v1/` and `views/`, which must not judge it. -/
private def checkerDir : IO System.FilePath := do
  let p := (← IO.appPath).parent.get! / "../../.."
  if ← isRegularFile (p / "V1/Controls/Core.lean") then return ← IO.FS.realPath p
  throw (IO.userError "checker installation unavailable (run the installed v1 or v1-test executable)")

initialize sessionRootRef : IO.Ref (Option System.FilePath) ← IO.mkRef none

/-- An atomic directory reservation isolates concurrent judgments without a clock. -/
private def sessionRoot (id : String) : IO System.FilePath := do
  if let some p ← sessionRootRef.get then return p
  let base := (← checkerDir) / ".control-work" / id / "runs"
  IO.FS.createDirAll base
  for n in [:10000] do
    let p := base / s!"run-{n}"
    try
      IO.FS.createDir p
      sessionRootRef.set (some p)
      return p
    catch _ =>
      if !(← isPathDir p) then throw (IO.userError "cannot reserve private control workspace")
  throw (IO.userError "private control workspace exhausted")

structure Declaration where
  name : String
  internalName : String
  file : String
  kind : String
  doc : String
  type : String
  text : String
  privateDecl : Bool
  hasSorry : Bool
  startLine : Nat
  endLine : Nat
  deriving Inhabited, Repr
structure LintFinding where
  rule : String
  decl : String
  file : String
  msg : String
  declSha256 : String
  deriving Inhabited, Repr
structure LintInput where
  declarations : Array Declaration
  sources : Array (String × String)
  users : Array String
  roots : Array String
  references : Array (String × Array String) := #[]
  deriving Inhabited

private def finding (rule : String) (d : Declaration) (msg : String) : LintFinding :=
  {rule, decl := d.name, file := d.file, msg, declSha256 := sha d.text}

/-- Reachability from the exported entry set, through elaborated types and
    values including compiler auxiliaries. An unused recursive component is red
    even though each of its declarations has an incoming reference. -/
def lintDead (i : LintInput) : Array LintFinding := Id.run do
  let mut reachable : Std.HashSet String := {}
  let mut todo := i.roots
  for d in i.declarations do
    if !d.privateDecl && i.roots.contains d.name then todo := todo.push d.internalName
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if reachable.contains n then continue
    reachable := reachable.insert n
    if let some (_,deps) := i.references.find? (·.1 == n) then
      for dep in deps do if !reachable.contains dep then todo := todo.push dep
  return i.declarations.filterMap fun d =>
    let isReachable := reachable.contains d.internalName || (!d.privateDecl && reachable.contains d.name)
    if #["theorem", "def", "opaque"].contains d.kind && !isReachable then
      some (finding "L-DEAD" d "unreachable from the exported declaration set") else none

/-- Duplicate statements, compared after Lean elaboration with full names. -/
def lintDup (i : LintInput) : Array LintFinding := Id.run do
  let mut seen : Std.HashMap String String := {}
  let mut out := #[]
  for d in i.declarations.qsort (fun a b => a.name < b.name) do
    if d.kind != "theorem" then continue
    if let some other := seen[d.type]? then out := out.push (finding "L-DUP" d ("same elaborated statement as " ++ other))
    else seen := seen.insert d.type d.name
  return out

private def mainEntry (s : String) : Bool :=
  let last := (s.splitOn ".").getLast?.getD ""
  last.startsWith "Prop" && !(String.ofList (last.toList.drop 4)).isEmpty && (last.toList.drop 4).all Char.isDigit

/-- Predicate/type declarations use capitals; theorem and definition leaf names
    use lower snake case, with Euclid's PropN entry spelling retained. -/
def lintName (i : LintInput) : Array LintFinding := i.declarations.filterMap fun d =>
  let leaf := (d.name.splitOn ".").getLast?.getD ""
  let snake := !leaf.isEmpty && (leaf.toList.head?.any (fun c => c.isLower || c == '_')) && leaf.toList.all (fun c => c.isLower || c.isDigit || c == '_' || c == '\'')
  let capital := !leaf.isEmpty && leaf.toList.head?.any Char.isUpper
  let good := if d.kind == "inductive" || d.kind == "axiom" then capital || snake else snake || mainEntry d.name
  if good then none else some (finding "L-NAME" d "declaration leaf does not follow its naming convention")

def lintDoc (i : LintInput) : Array LintFinding := i.declarations.filterMap fun d =>
  if !d.privateDecl && (trimStr d.doc).isEmpty then some (finding "L-DOC" d "public declaration has no docstring") else none

/-- Style has a stable declaration anchor. Module-level whitespace is anchored
    by its module and bound to that entire module's current source. -/
def lintStyle (i : LintInput) : Array LintFinding := Id.run do
  let mut out : Array LintFinding := #[]
  for (file,src) in i.sources do
    let lines := (src.splitOn "\n").toArray
    for line in [:lines.size] do
      let s := lines[line]!
      if s.contains '\t' || s.endsWith " " || s.length > 120 then
        let d? := i.declarations.find? (fun d => d.file == file && d.startLine <= line+1 && line+1 <= d.endLine)
        let decl := d?.map (·.name) |>.getD (file.replace "/" "." |>.replace ".lean" "")
        if out.any (fun f => f.decl == decl) then continue
        out := out.push {rule := "L-STYLE", decl, file, msg := s!"source style at line {line+1}: tab, trailing space or more than 120 columns", declSha256 := sha (d?.map (·.text) |>.getD src)}
  return out

def lintAxiom (i : LintInput) : Array LintFinding := Id.run do
  let mut declSet : Std.HashSet String := {}
  for d in i.declarations do
    declSet := declSet.insert d.internalName
  let mut refMap : Std.HashMap String (Array String) := {}
  for (n, deps) in i.references do
    refMap := refMap.insert n deps
  let mut ownedAux : Std.HashMap String (Array String) := {}
  for (n, _) in i.references do
    if declSet.contains n then continue
    let mut best : Option String := none
    for d in i.declarations do
      let pre := d.internalName ++ "."
      if n.startsWith pre then
        if best.all (fun b => d.internalName.length > b.length) then
          best := some d.internalName
    if let some owner := best then
      ownedAux := ownedAux.insert owner ((ownedAux.getD owner #[]).push n)
  return i.declarations.filterMap fun d =>
    let auxUsesSorry := Id.run do
      let mut seen : Std.HashSet String := {}
      let mut todo : Array String := #[d.internalName] ++ (ownedAux.getD d.internalName #[])
      while !todo.isEmpty do
        let cur := todo.back!
        todo := todo.pop
        if seen.contains cur then continue
        seen := seen.insert cur
        for dep in refMap.getD cur #[] do
          if dep == "sorryAx" then return true
          if !declSet.contains dep && !seen.contains dep then
            todo := todo.push dep
      return false
    if (d.kind == "axiom" && !d.file.startsWith "Elements/Foundations/") || d.hasSorry || auxUsesSorry then
      some (finding "L-AXIOM" d "axiom outside Foundations or declaration using sorryAx") else none

private def handlers : Array (String × (LintInput → Array LintFinding)) := #[
  ("V1.Controls.B91.lintDead", lintDead), ("V1.Controls.B91.lintDup", lintDup),
  ("V1.Controls.B91.lintName", lintName), ("V1.Controls.B91.lintDoc", lintDoc),
  ("V1.Controls.B91.lintStyle", lintStyle), ("V1.Controls.B91.lintAxiom", lintAxiom)]
private def capabilities : Array (String × String) := #[
  ("L-DEAD", "dead-code"), ("L-DUP", "duplicates"), ("L-NAME", "naming"),
  ("L-DOC", "documentation"), ("L-STYLE", "source-style"), ("L-AXIOM", "stray-axioms")]
structure Rule where
  id : String
  capability : String
  linter : String
  good : String
  bad : String
  limits : String
  deriving Inhabited
private def strings (v : Base.Value) (key : String) : Option (Array String) := valField? v key >>= valList? >>= (·.mapM valStr?)
private def parseRules (txt : String) : Except String (Array Rule) := do
  let doc ← parseTomlStr txt
  let some rows := valField? doc "rule" >>= valList? | throw "missing rule array"
  if rows.isEmpty then throw "empty catalogue"
  let mut out := #[]
  for row in rows do
    let some id := valFieldStr? row "id" | throw "rule has no id"
    let some capability := valFieldStr? row "capability" | throw "rule has no capability"
    let some linter := valFieldStr? row "linter" | throw "rule has no linter"
    let some good := valFieldStr? row "good" | throw "rule has no good fixture"
    let some bad := valFieldStr? row "bad" | throw "rule has no bad fixture"
    let some limits := valFieldStr? row "limits" | throw "rule has no limits"
    if #[id,capability,linter,limits].any (fun s => (trimStr s).isEmpty) || !validPath good || !validPath bad || out.any (fun r => r.id == id || r.capability == capability) then throw "empty, duplicate or unsafe catalogue field"
    out := out.push {id,capability,linter,good,bad,limits}
  return out

private def digits (s : String) (n : Nat) : Bool := s.length == n && s.toList.all Char.isDigit
private def validStamp (s : String) : Bool := Id.run do
  let parts := (s.replace "t" "T" |>.replace "z" "Z").splitOn "T"
  let [date,clock] := parts | return false
  let [year,month,day] := date.splitOn "-" | return false
  if !digits year 4 || !digits month 2 || !digits day 2 then return false
  let y := year.toNat!; let m := month.toNat!; let d := day.toNat!
  let leap := y % 4 == 0 && (y % 100 != 0 || y % 400 == 0)
  let days := (#[0,31,if leap then 29 else 28,31,30,31,30,31,31,30,31,30,31] : Array Nat)
  if m < 1 || m > 12 || d < 1 || d > days[m]! then return false
  let mut clock := clock
  if clock.endsWith "Z" then clock := String.ofList clock.toList.dropLast
  else
    if clock.length < 14 then return false
    let zone := String.ofList (clock.toList.drop (clock.length-6))
    let a := zone.toList.toArray
    if !(a[0]! == '+' || a[0]! == '-') || a[3]! != ':' then return false
    let hh := String.ofList (a.extract 1 3).toList
    let mm := String.ofList (a.extract 4 6).toList
    if !digits hh 2 || !digits mm 2 || hh.toNat! > 23 || mm.toNat! > 59 then return false
    clock := String.ofList (clock.toList.take (clock.length-6))
  let [hh,mm,ss] := clock.splitOn ":" | return false
  let sec := ss.splitOn "."
  let seconds := sec.headD ""
  if sec.length > 2 || (sec.length == 2 && ((sec[1]!).isEmpty || !(sec[1]!).toList.all Char.isDigit)) then return false
  return digits hh 2 && digits mm 2 && digits seconds 2 && hh.toNat! < 24 && mm.toNat! < 60 && seconds.toNat! <= 60

-- ADAPT B-91 item 3: the private authority validator is gone; `CoreIn.authority` (the frozen parser) is the one reading.

structure Exemption where
  rule : String
  decl : String
  ruling : String
  declSha256 : String
  deriving Inhabited
private def parseExemptions (txt : String) : Except String (Array Exemption) := do
  let rows := splitNonEmptyLines txt
  if rows[0]? != some "rule\tdecl\truling\tdecl_sha256" then throw "bad exemption header"
  let mut out := #[]
  for row in rows.extract 1 rows.size do
    match row.splitOn "\t" with
    | [rule,decl,ruling,declSha256] =>
      if !capabilities.any (·.1 == rule) || decl.isEmpty || ruling.isEmpty || !isHexLower64 declSha256 || out.any (fun e => e.rule == rule && e.decl == decl) then throw "invalid or duplicate exemption"
      out := out.push {rule,decl,ruling,declSha256}
    | _ => throw "bad exemption row"
  return out

private def sourceRange (text : String) (sl sc el ec : Nat) : Except String String := do
  let lines := (text.splitOn "\n").toArray
  if sl == 0 || el < sl || el > lines.size then throw "invalid declaration source range"
  let mut out := ""
  for l in [sl-1:el] do
    let chars := lines[l]!.toList.toArray
    let a := if l == sl-1 then sc else 0
    let b := if l == el-1 then ec else chars.size
    if a > b || b > chars.size then throw "invalid source columns"
    out := out ++ String.ofList (chars.extract a b).toList ++ (if l+1 < el then "\n" else "")
  if out.isEmpty then throw "empty declaration text"
  return out

private def lintRootSkipDirs : List String :=
  [".git", ".lake", ".v1-work", ".test-work", ".control-work", ".v1-inputs", "v1"]

/-- R819.2: the lint judges the release cut, not the whole tree. A judged path counts only when the rules of the
    running checker's own include list (`book-I-include.txt`, the list `v1 cut` reads) admit it, by `V1.includedBy`,
    the cut's own rule; Lean sources outside the cut (scratch, nested Lake packages) are not B-91's inputs. The rule
    fixtures' trees are judged whole (`admitAll`). An absent, unreadable, empty or malformed list is red. -/
private def cutAdmits (v1 : System.FilePath) : IO (Except Finding (String × (String → Bool))) := do
  match ← checked v1 "book-I-include.txt" "checker/book-I-include.txt" with
  | .error f => return .error f
  | .ok txt =>
    match V1.parseIncludeText txt with
    | .ok rules => return .ok (txt, V1.includedBy rules)
    | .error e => return .error { key := "input_malformed:checker/book-I-include.txt", msg := "checker/book-I-include.txt: " ++ e }

private def admitAll : String → Bool := fun _ => true

/-- The `import` line's module for a staged source, each segment in guillemets: a cut file may hold a hyphen
    (`tests/r771-audit-test.lean`). A stem Lean cannot name one way (a `.`, a guillemet, a line break, an empty
    segment) is red. -/
private def importModule (rel : String) : Except String String := do
  let stem := String.ofList (rel.toList.take (rel.length - 5))
  let segs := stem.splitOn "/"
  if stem.isEmpty || stem.contains '.' || stem.contains '«' || stem.contains '»' || stem.contains '\n' || stem.contains '\r' || segs.any String.isEmpty then
    throw "unsupported Lean module path"
  return String.intercalate "." (segs.map fun seg => s!"«{seg}»")

private def parseProbe (txt : String) (sources : Array (String × String)) (roots : Array String) : Except String LintInput := do
  let doc ← parseJsonStr txt
  let some rows := valField? doc "declarations" >>= valList? | throw "probe lacks declarations"
  let some users := strings doc "users" | throw "probe lacks users"
  if rows.isEmpty then throw "probe has zero declarations"
  let some graph := valField? doc "references" >>= valList? | throw "probe lacks reference graph"
  let references ← graph.mapM fun row => do
    let some name := valFieldStr? row "name" | throw "graph row lacks name"
    let some deps := strings row "deps" | throw "graph row lacks dependencies"
    pure (name,deps)
  let mut declarations := #[]
  for row in rows do
    let some name := valFieldStr? row "name" | throw "missing name"
    let some internalName := valFieldStr? row "internal_name" | throw "missing internal name"
    let some mod := valFieldStr? row "module" | throw "missing module"
    let some kind := valFieldStr? row "kind" | throw "missing kind"
    let some doc := valFieldStr? row "doc" | throw "missing doc"
    let some type := valFieldStr? row "type" | throw "missing type"
    let some privateDecl := valField? row "private" >>= valBool? | throw "missing private flag"
    let some hasSorry := valField? row "sorry" >>= valBool? | throw "missing sorry flag"
    let some sl := valField? row "start_line" >>= valNat? | throw "missing source range"
    let some sc := valField? row "start_col" >>= valNat? | throw "missing source range"
    let some el := valField? row "end_line" >>= valNat? | throw "missing source range"
    let some ec := valField? row "end_col" >>= valNat? | throw "missing source range"
    let file := mod.replace "." "/" ++ ".lean"
    let some (_,src) := sources.find? (·.1 == file) | throw "declaration source not in staged inventory"
    let text ← sourceRange src sl sc el ec
    if declarations.any (fun d => d.internalName == internalName) then throw "duplicate declaration identity"
    declarations := declarations.push {name,internalName,file,kind,doc,type,text,privateDecl,hasSorry,startLine := sl,endLine := el}
  -- s5-w2 (B-91 F2): a `private` user name two modules share is qualified by its module; names stay unique.
  let parsed : Array Declaration := declarations
  let named : Array Declaration := parsed.map fun d =>
    if d.privateDecl && (parsed.filter (·.name == d.name)).size > 1 then
      let mod := (String.ofList (d.file.toList.take (d.file.length - 5))).replace "/" "."
      { d with name := mod ++ "." ++ d.name }
    else d
  if named.any (fun d => (named.filter (·.name == d.name)).size > 1) then throw "duplicate declaration identity"
  return {declarations := named, sources, users, roots, references}

-- The probe names a declaration's module unescaped (`toString (escape := false)`), as `b91Modules` holds it: the module
-- of `tests/r771-audit-test.lean` is `tests.«r771-audit-test»`, which `b91Modules` holds as `tests.r771-audit-test`.
private def probeSource : String := "open Lean Elab Command\npartial def b91Canonical : Expr → Expr\n  | .forallE _ d b bi => .forallE Name.anonymous (b91Canonical d) (b91Canonical b) bi\n  | .lam _ d b bi => .lam Name.anonymous (b91Canonical d) (b91Canonical b) bi\n  | .letE _ t v b n => .letE Name.anonymous (b91Canonical t) (b91Canonical v) (b91Canonical b) n\n  | .mdata _ b => b91Canonical b\n  | .app f a => .app (b91Canonical f) (b91Canonical a)\n  | .proj n i b => .proj n i (b91Canonical b)\n  | e => e\nelab \"#b91_probe \" out:str : command => do\n  let env ← getEnv\n  let mut rows : Array Json := #[]\n  let mut users : Array String := #[]\n  let mut references : Array Json := #[]\n  for (n,ci) in env.constants.toList do\n    let some idx := env.getModuleIdxFor? n | continue\n    let mod := env.header.moduleNames[idx.toNat]!.toString (escape := false)\n    if !b91Modules.contains mod then continue\n    for dep in ci.type.getUsedConstants do users := users.push dep.toString\n    if let some value := ci.value? (allowOpaque := true) then\n      for dep in value.getUsedConstants do users := users.push dep.toString\n    let deps := ci.type.getUsedConstants ++ ((ci.value? (allowOpaque := true)).map Expr.getUsedConstants |>.getD #[])\n    references := references.push (Json.mkObj [(\"name\",toJson n.toString),(\"deps\",toJson (deps.map Name.toString))])\n    let some range ← findDeclarationRanges? n | continue\n    let kind := match ci with\n      | .thmInfo _ => \"theorem\" | .defnInfo _ => \"def\" | .opaqueInfo _ => \"opaque\"\n      | .axiomInfo _ => \"axiom\" | .inductInfo _ => \"inductive\" | _ => \"generated\"\n    if kind == \"generated\" then continue\n    let userName := if isPrivateName n then privateToUserName n else n\n    if userName.isInternal && (userName.components.any Name.isNum || isAuxRecursor env n || isNoConfusion env n || Meta.isMatcherCore env n || env.isProjectionFn n || (range.range.pos == range.selectionRange.pos && range.range.endPos == range.selectionRange.endPos)) then continue\n    let name := if isPrivateName n then (privateToUserName n).toString else n.toString\n    let doc := (← findDocString? env n).getD \"\"\n    let ty := reprStr (b91Canonical ci.type)\n    rows := rows.push (Json.mkObj [\n      (\"name\",toJson name),(\"internal_name\",toJson n.toString),(\"module\",toJson mod),(\"kind\",toJson kind),\n      (\"doc\",toJson doc),(\"private\",toJson (isPrivateName n)),(\"type\",toJson ty),\n      (\"sorry\",toJson (deps.contains ``sorryAx)),\n      (\"start_line\",toJson range.range.pos.line),(\"start_col\",toJson range.range.pos.column),\n      (\"end_line\",toJson range.range.endPos.line),(\"end_col\",toJson range.range.endPos.column)])\n  liftIO <| IO.FS.writeFile out.getString (Json.mkObj [(\"declarations\",toJson rows),(\"users\",toJson users),(\"references\",toJson references)]).compress\n  liftIO <| IO.println \"b91-probe: PASS\"\n"

private def inspect (inp : CoreIn) (tree : System.FilePath) (roots : Array String) (admit : String → Bool) : IO (Except CoreOut LintInput) := do
  if let .error f ← Shared.validateBuildInputs tree then return .error (.ofFindings #[f])
  let v1 ← checkerDir
  let entries ← walkTreeEntries tree [] lintRootSkipDirs
  let mut sources : Array (String × String) := #[]
  for (rel,kind) in entries do
    if !rel.endsWith ".lean" then continue
    if !admit rel then continue
    if kind != .file then return .error (failAt "input_unreadable" [rel] "non-regular Lean source")
    if let .error e := importModule rel then return .error (failAt "input_malformed" [rel] e)
    let txt ← match ← checked tree rel rel with
      | .ok t => pure t | .error f => return .error (.ofFindings #[f])
    if let .error _ := Fidelity.scan txt then return .error (failAt "input_malformed" [rel] "malformed Lean source")
    sources := sources.push (rel,txt)
  if sources.isEmpty then return .error (fail "input_empty:Lean-sources" "no Lean source files")
  let lakeTxt ← match ← checked tree "lakefile.toml" "lakefile.toml" with
    | .ok t => pure t | .error f => return .error (.ofFindings #[f])
  let toolchain ← match ← checked tree "lean-toolchain" "lean-toolchain" with
    | .ok t => pure t | .error f => return .error (.ofFindings #[f])
  if trimStr toolchain != trimStr (← IO.FS.readFile (v1 / "lean-toolchain")) then
    return .error (fail "input_malformed:lean-toolchain" "unsupported toolchain; no download is permitted")
  let config ← match parseTomlStr lakeTxt with
    | .ok d => pure d | .error _ => return .error (fail "input_malformed:lakefile.toml" "malformed package configuration")
  if (valField? config "require").isSome || (valFieldStr? config "srcDir").any (· != ".") then
    return .error (fail "input_malformed:lakefile.toml" "external dependencies or source roots are not permitted")
  if let some libs := valField? config "lean_lib" >>= valList? then
    if libs.any (fun lib => (valFieldStr? lib "srcDir").any (· != ".")) then
      return .error (fail "input_malformed:lakefile.toml" "external source roots are not permitted")
  let sourceKey := sha (lakeTxt ++ toolchain ++ String.intercalate "\n" (sources.map fun (p,t) => p ++ "\t" ++ sha t).toList)
  let stage := (← sessionRoot "B91") / "build" / sourceKey
  IO.FS.createDirAll stage
  IO.FS.writeFile (stage / "lakefile.toml") lakeTxt
  IO.FS.writeFile (stage / "lean-toolchain") toolchain
  for (rel,txt) in sources do
    let p := stage / rel
    IO.FS.createDirAll p.parent.get!
    IO.FS.writeFile p txt
  let targets ← match ← discoverShippedTargets stage with
    | .ok ts => pure ts | .error _ => return .error (fail "input_malformed:lakefile.toml" "cannot discover Lean modules")
  let limit ← resolveStepTimeoutMs "lint" inp.timeoutMs? inp.stepTimeouts
  let r ← runProcTimed "lake" (#["build"] ++ targets.buildModules) (some stage) #[("LEAN_ABORT_ON_PANIC", some "1")] (some limit)
  if r.timedOut then return .error (.ofTimeout "lint" "lint build exceeded limit")
  if r.exitCode != 0 then return .error (fail "lint_failed" "staged Lean build failed")
  let probe := stage / "B91Probe.lean"
  let result := stage / "lint-probe.json"
  if ← isRegularFile result then IO.FS.removeFile result
  let allModules := sources.map (fun (p,_) => String.ofList (p.toList.take (p.length - 5)) |>.replace "/" ".")
  let mut importLines : Array String := #[]
  for (rel,_) in sources do
    let imp ← match importModule rel with
      | .ok m => pure m | .error e => return .error (failAt "input_malformed" [rel] e)
    importLines := importLines.push ("import " ++ imp)
    let stem := String.ofList (rel.toList.take (rel.length - 5))
    let mod := stem.replace "/" "."
    if targets.buildModules.contains mod then continue
    let out := stage / ".lake/build/lib/lean" / (stem ++ ".olean")
    IO.FS.createDirAll out.parent.get!
    let r ← runProcTimed "lake" #["env", "lean", "-o", out.toString, rel] (some stage) #[("LEAN_ABORT_ON_PANIC", some "1")] (some limit)
    if r.timedOut then return .error (.ofTimeout "lint" "source inspection compilation timed out")
    if r.exitCode != 0 then return .error (fail "lint_failed" ("source module failed: " ++ rel))
  let imports := String.intercalate "\n" importLines.toList
  let moduleDecl := "def b91Modules : Array String := #[" ++ String.intercalate "," (allModules.map Fidelity.jsonQuote).toList ++ "]\n"
  IO.FS.writeFile probe ("import Lean\n" ++ imports ++ "\n" ++ moduleDecl ++ probeSource ++ "\n#b91_probe " ++ Fidelity.jsonQuote "lint-probe.json" ++ "\n")
  let r ← runProcTimed "lake" #["env", "lean", probe.toString] (some stage) #[("LEAN_ABORT_ON_PANIC", some "1")] (some limit)
  if r.timedOut then return .error (.ofTimeout "lint" "live lint inspection exceeded limit")
  if r.exitCode != 0 || splitNonEmptyLines r.stdout != #["b91-probe: PASS"] then
    return .error (fail "lint_failed" ("live inspection failed: " ++ clipStr ((r.stdout ++ r.stderr).replace v1.toString "v1") 180))
  let txt ← match ← checked stage "lint-probe.json" "lint-probe.json" with
    | .ok t => pure t | .error f => return .error (.ofFindings #[f])
  match parseProbe txt sources roots with
  | .error e => return .error (fail "input_malformed:lint-probe.json" e)
  | .ok i => return .ok i

/-- Reject hidden counts, a different tree, skipped/duplicate completion lines,
    unknown rules and malformed TSV. Header-only findings is the expected empty
    set only after all six rules completed on a nonempty inspected edition. -/
def validateReport (text digest : String) (required : Array String) : Except String (Array (String × String × String × String)) := do
  let lines := splitNonEmptyLines text
  if lines[0]? != some "rule\tdecl\tfile\tmessage" then throw "findings_hidden"
  let mut rows := #[]
  let mut completed := #[]
  let mut summaries : Array String := #[]
  for line in lines.extract 1 lines.size do
    if line.startsWith "complete\t" then
      let id := String.ofList (line.toList.drop 9)
      if completed.contains id || !required.contains id then throw "findings_hidden"
      completed := completed.push id
    else if line.startsWith "lint: " then summaries := summaries.push line
    else
      match line.splitOn "\t" with
      | [r,d,f,m] =>
        if !required.contains r || d.isEmpty || f.isEmpty || m.isEmpty then throw "findings_hidden"
        rows := rows.push (r,d,f,m)
      | _ => throw "findings_hidden"
  for id in required do if !completed.contains id then throw ("skipped:" ++ id)
  if summaries.size != 1 || lines.back? != summaries.back? then throw "findings_hidden"
  let expected := s!"lint: {rows.size} findings, tree {digest}"
  if summaries[0]! != expected then
    if !(summaries[0]!.endsWith ("tree " ++ digest)) then throw "tree_mismatch" else throw "findings_hidden"
  return rows

private def report (findings : Array LintFinding) (rules : Array Rule) (digest : String) : String :=
  let safe := fun s : String => s.replace "\t" " " |>.replace "\r" " " |>.replace "\n" " "
  "rule\tdecl\tfile\tmessage\n" ++ String.join (findings.toList.map fun f => s!"{f.rule}\t{f.decl}\t{f.file}\t{safe f.msg}\n") ++
  String.join (rules.toList.map fun r => s!"complete\t{r.id}\n") ++ s!"lint: {findings.size} findings, tree {digest}\n"

private def ruleFixtures (inp : CoreIn) (v1 : System.FilePath) (rules : Array Rule) : IO (Except CoreOut Unit) := do
  for rule in rules do
    let some (_,run) := handlers.find? (·.1 == rule.linter) | return .error (failAt "linter_unresolved" [rule.id] "catalogued Lean linter does not resolve")
    for (label,rel) in #[("good",rule.good),("bad",rule.bad)] do
      if !rel.startsWith "fixtures/" || !rel.endsWith ".lean" then return .error (fail "input_malformed:Lint/CATALOGUE.toml" "fixture path outside Lint/fixtures")
      let txt ← match ← checked (v1 / "Lint") rel ("Lint/" ++ rel) with
        | .ok t => pure t | .error f => return .error (.ofFindings #[f])
      let tree := (← sessionRoot "B91") / "fixtures" / (sha txt)
      IO.FS.createDirAll tree
      IO.FS.writeFile (tree / "LintFixture.lean") txt
      IO.FS.writeFile (tree / "lakefile.toml") "name = \"lintfixture\"\n[[lean_lib]]\nname = \"LintFixture\"\n"
      let toolchain ← IO.FS.readFile (v1 / "lean-toolchain")
      IO.FS.writeFile (tree / "lean-toolchain") toolchain
      let observed ← match ← inspect inp tree #["LintFixture.entry"] admitAll with
        | .ok i => pure i | .error e => return .error e
      let fs := run observed
      if (label == "good" && !fs.isEmpty) || (label == "bad" && !fs.any (·.rule == rule.id)) then
        return .error (failAt "fixture_misclassified" [rule.id, label] "catalogued linter misclassified its live fixture")
  return .ok ()

/-- Digest only B-91's declared tree inputs (build config and staged `.lean` files, those of the cut: `admit`),
    never `.v1-inputs/` or undeclared files in the judged tree. -/
private def lintTreeDigest (tree : System.FilePath) (admit : String → Bool) : IO (Except Finding String) := do
  if let .error f ← Shared.validateBuildInputs tree then return .error f
  if !(← isPathDir tree) then return .error (inputUnreadable "Lean-sources" "tree is not a directory")
  let entries ← try walkTreeEntries tree [] lintRootSkipDirs true catch _ =>
    return .error (inputUnreadable "Lean-sources" "cannot enumerate judged tree")
  let mut rels : Array String := #["lakefile.toml", "lean-toolchain"]
  if (← (tree / "lake-manifest.json").pathExists) || (← isSymlinkPath (tree / "lake-manifest.json")) then
    rels := rels.push "lake-manifest.json"
  for (rel, kind) in entries do
    if !rel.endsWith ".lean" then continue
    if !admit rel then continue
    if kind != .file then return .error (inputUnreadable (keyAnchor rel) s!"{rel}: non-regular Lean source")
    rels := rels.push rel
  let mut manifest := ""
  for rel in sortStrs rels do
    match ← checked tree rel rel with
    | .error f => return .error f
    | .ok txt => manifest := manifest ++ sha txt ++ "  " ++ rel ++ "\n"
  return .ok (sha manifest)

private def runCore (inp : CoreIn) : IO CoreOut := do
  try
    let some pd := inp.policy? | return fail "input_missing:--policy" "live lint requires owner policy"
    let reqTxt ← match ← checked pd "LINT-REQUIRED.toml" "policy/LINT-REQUIRED.toml" with
      | .ok t => pure t | .error f => return .ofFindings #[f]
    let req ← match parseTomlStr reqTxt with
      | .ok d => pure d | .error e => return fail "input_malformed:policy/LINT-REQUIRED.toml" e
    let some required := strings req "capabilities" | return fail "input_malformed:policy/LINT-REQUIRED.toml" "missing capabilities array"
    if required.isEmpty then return fail "input_empty:policy/LINT-REQUIRED.toml" "no required capabilities"
    if sortStrs required != sortStrs (capabilities.map (·.2)) then return fail "input_malformed:policy/LINT-REQUIRED.toml" "required capabilities differ from the six owner-required rules"
    let v1 ← checkerDir
    let catalogue? := valFieldStr? req "catalogue"
    if (valField? req "catalogue").isSome && catalogue?.isNone then return fail "input_malformed:policy/LINT-REQUIRED.toml" "catalogue must be a string path"
    if catalogue?.any (fun p => !validPath p) then return fail "input_malformed:policy/LINT-REQUIRED.toml" "unsafe catalogue path"
    let catRoot := if catalogue?.isSome then pd else v1
    let catRel := catalogue?.getD "Lint/CATALOGUE.toml"
    let catAnchor := if catalogue?.isSome then "policy/" ++ catRel else catRel
    let catTxt ← match ← checked catRoot catRel catAnchor with
      | .ok t => pure t | .error f => return .ofFindings #[f]
    let rules ← match parseRules catTxt with
      | .ok rs => pure rs | .error e => return failAt "input_malformed" [catAnchor] e
    for cap in required do
      if !rules.any (·.capability == cap) then return failAt "rule_missing" [cap] "required capability has no catalogued rule"
    for rule in rules do
      if !(capabilities.contains (rule.id,rule.capability)) then return failAt "input_malformed" [catAnchor] "rule id/capability mismatch"
      if !(handlers.any (·.1 == rule.linter)) then return failAt "linter_unresolved" [rule.id] "Lean linter name unresolved"
      let expected := handlers[(capabilities.findIdx? (·.1 == rule.id)).getD 0]!.1
      if rule.linter != expected then return failAt "linter_unresolved" [rule.id] "linter does not implement this capability"
    let exTxt ← match ← checked pd "LINT-EXEMPT.tsv" "policy/LINT-EXEMPT.tsv" with
      | .ok t => pure t | .error f => return .ofFindings #[f]
    let exemptions ← match parseExemptions exTxt with
      | .ok es => pure es | .error e => return fail "input_malformed:policy/LINT-EXEMPT.tsv" e
    let authorityTxt ← match ← checked pd "AUTHORITY.toml" "policy/AUTHORITY.toml" with
      | .ok t => pure t | .error f => return .ofFindings #[f]
    let authority ← match ← inp.authority with
      | .ok t => pure t | .error f => return .ofFindings #[f]
    let mut fixtureInputs : Array (String × String) := #[]
    for rule in rules do
      for rel in #[rule.good,rule.bad] do
        let txt ← match ← checked (v1 / "Lint") rel ("Lint/" ++ rel) with
          | .ok t => pure t | .error f => return .ofFindings #[f]
        fixtureInputs := fixtureInputs.push (rel,txt)
    let (includeTxt, admit) ← match ← cutAdmits v1 with
      | .ok r => pure r | .error f => return .ofFindings #[f]
    for unit in inp.units do
      let rel := s!"Elements/BookI/Prop{pad2 unit.num}.lean"
      if !admit rel then return failAt "input_malformed" ["checker/book-I-include.txt"] s!"cut include list excludes required source {rel}"
      if let .error f ← checked inp.tree rel rel then return .ofFindings #[f]
    for rel in #["Certificate/Facts.lean", "Certificate/ReleaseI.lean"] do
      if !admit rel then return failAt "input_malformed" ["checker/book-I-include.txt"] s!"cut include list excludes required source {rel}"
      if let .error f ← checked inp.tree rel rel then return .ofFindings #[f]
    if let .error e ← ruleFixtures inp v1 rules then return e
    let digest ← match ← lintTreeDigest inp.tree admit with
      | .ok d => pure d | .error f => return .ofFindings #[f]
    let roots := inp.units.map (fun u => s!"Elements.BookI.Prop{u.num}")
    let observed ← match ← inspect inp inp.tree roots admit with
      | .ok i => pure i | .error e => return e
    let mut findings : Array LintFinding := #[]
    for rule in rules do
      let some (_,run) := handlers.find? (·.1 == rule.linter) | return failAt "skipped" [rule.id] "required rule did not run"
      findings := findings ++ run observed
    let text := report findings rules digest
    if let .error e := validateReport text digest (rules.map (·.id)) then return fail e "invalid lint report"
    let after ← match ← lintTreeDigest inp.tree admit with
      | .ok d => pure d | .error f => return .ofFindings #[f]
    if after != digest then return fail "tree_mismatch" "tree changed during live lint"
    let work := v1 / ".control-work/B91/reports" / digest
    IO.FS.createDirAll work
    IO.FS.writeFile (work / "lint.tsv") text
    let mut fs : Array Finding := #[]
    for ex in exemptions do
      if !(authority.grants s!"lint-exempt:{ex.rule}:{ex.decl}").contains ex.ruling then
        fs := fs.push {key := mkKey "exempt_unapproved" [keyAnchor ex.rule, keyAnchor ex.decl], msg := s!"{ex.rule}:{ex.decl}: no in-force grant for the named exemption ruling"}
      let current := (observed.declarations.find? (·.name == ex.decl)).map (fun d => sha d.text)
      let current := current.orElse (fun _ => (observed.sources.find? (fun (p,_) => (p.replace "/" "." |>.replace ".lean" "") == ex.decl)).map (fun (_,s) => sha s))
      if current != some ex.declSha256 then fs := fs.push {key := mkKey "exempt_stale" [keyAnchor ex.rule, keyAnchor ex.decl], msg := s!"{ex.rule}:{ex.decl}: exemption does not bind current declaration text"}
    for f in findings do
      let approved := exemptions.any fun ex => ex.rule == f.rule && ex.decl == f.decl && ex.declSha256 == f.declSha256 && (authority.grants s!"lint-exempt:{ex.rule}:{ex.decl}").contains ex.ruling
      if !approved then fs := fs.push {key := mkKey "finding" [keyAnchor f.rule, keyAnchor f.decl], msg := f.decl ++ " (" ++ f.file ++ "): " ++ f.msg ++ "; decl_sha256=" ++ f.declSha256}
    for (root,rel,anchor,expected) in #[(pd,"LINT-REQUIRED.toml","policy/LINT-REQUIRED.toml",reqTxt),(catRoot,catRel,catAnchor,catTxt),(pd,"LINT-EXEMPT.tsv","policy/LINT-EXEMPT.tsv",exTxt),(pd,"AUTHORITY.toml","policy/AUTHORITY.toml",authorityTxt)] do
      match ← checked root rel anchor with
      | .error f => return .ofFindings #[f]
      | .ok now => if now != expected then return failAt "input_malformed" [anchor] "policy changed during live lint"
    for (rel,expected) in fixtureInputs do
      match ← checked (v1 / "Lint") rel ("Lint/" ++ rel) with
      | .error f => return .ofFindings #[f]
      | .ok now => if now != expected then return failAt "input_malformed" ["Lint/" ++ rel] "linter fixture changed during live lint"
    match ← checked v1 "book-I-include.txt" "checker/book-I-include.txt" with
    | .error f => return .ofFindings #[f]
    | .ok now => if now != includeTxt then return failAt "input_malformed" ["checker/book-I-include.txt"] "cut include list changed during live lint"
    return .ofFindings fs
  catch _ => return fail "input_unreadable:lint" "cannot read or stage live lint inputs"

/-- Preserve ordinary semantic anchors. Text which cannot be a key segment
    (for example a numeric reference or a colon-bearing input field) receives
    a content anchor, with its original identity retained in the message. -/
def core (inp : CoreIn) : IO CoreOut := Shared.withTreeInputs inp do
  let out ← runCore inp
  return {out with findings := out.findings.map fun f =>
    -- ADAPT E-d (TWIN of A23/A28/A41 `safeKeys`; MERGE-RULES M6): re-anchor only an offending segment by `hashAnchor`.
    if (keyLint f.key).isNone then f else
      match f.key.splitOn ":" with
      | cause :: anchors =>
        let fixA := fun (a : String) => if (anchorForm? a).isSome then a else hashAnchor a
        {key := mkKey (if isCauseName cause then cause else "input_malformed") (anchors.map fixA),
         msg := f.msg ++ " (anchor " ++ f.key ++ ")"}
      | [] => f}

def control : Control := {
  id := "B-91", family := "book", scope := "global",
  control := "Live Lean lint covers every required capability", redWhen := "missing rule, misclassified fixture, hidden finding or unapproved finding",
  upstream := "every Lean source, lint catalogue and owner exemptions", release := "v1",
  -- R603.14's fold table, bound by X10 `registryCoverage` (lane relfolds, gofaster8; RELGATE X20): B-92, lint findings
  -- repaired or covered by an exact named exemption. The six linters live in this file and run whatever another lint
  -- configuration says, and a finding no exemption covers is `finding`; a required rule cannot be dropped
  -- (`rule_missing`, or `input_malformed` on policy/LINT-REQUIRED.toml when its set is not the six); an exemption row
  -- names its ruling (else `input_malformed` on policy/LINT-EXEMPT.tsv), needs an in-force grant of it
  -- (`exempt_unapproved`) and binds the declaration's current bytes (`exempt_stale`). A deferred revisit recorded
  -- complete without its evidence is B-40's (`done_unevidenced`, `expired_unresolved`).
  folds := #["B-92"],
  note := "Six typed Lean linters live in this file, exercised on good/bad compiled fixtures; no saved-summary pass",
  edges := #[{id := "lint_suite", fromPats := #["foundations", "proof:u", "companions", "overlaps", "policy", "checker", "evaluation"], toPat := "lint", check := "lint_suite", status := .built, order := 380}],
  routes := #[{check := "lint_suite", clean := "testdata/chain/B-91/clean", plant := "testdata/chain/B-91/plant-dead", target := "lint", key := "finding:L-DEAD:Elements.BookI.Prop1.unusedHelper"}],
  plants := #[
    {check := "lint_suite", fixture := "testdata/chain/B-91/plant-catalogue-type", target := "lint", key := "input_malformed:policy/LINT-REQUIRED.toml"},
    {check := "lint_suite", fixture := "testdata/chain/B-91/plant-private-dead", target := "lint", key := "finding:L-DEAD:Elements.BookI.Prop1.hidden"},
    {check := "lint_suite", fixture := "testdata/chain/B-91/plant-duplicate-binders", target := "lint", key := "finding:L-DUP:Elements.BookI.Prop1.alpha_second"},
    {check := "lint_suite", fixture := "testdata/chain/B-91/plant-authority-malformed", target := "lint", key := "input_malformed:policy/AUTHORITY.toml"},
    {check := "lint_suite", fixture := "testdata/chain/B-91/plant-cycle", target := "lint", key := "finding:L-DEAD:Elements.BookI.Prop1.cycle_a"},
    {check := "lint_suite", fixture := "testdata/chain/B-91/plant-doc-rule", target := "lint", key := "rule_missing:documentation"},
    {check := "lint_suite", fixture := "testdata/chain/B-91/plant-exempt-stale", target := "lint", key := "exempt_stale:L-DEAD:Elements.BookI.Prop1.unusedHelper"},
    {check := "lint_suite", fixture := "testdata/chain/B-91/plant-unapproved", target := "lint", key := "exempt_unapproved:L-DEAD:Elements.BookI.Prop1.unusedHelper"},
    {check := "lint_suite", fixture := "testdata/chain/B-91/plant-missing-policy", target := "lint", key := "input_missing:--policy"},
    -- ADAPT B-91 item 2 (CONTROL-AUTHORS 5): an authority reader needs `--at`; and the whole schema.
    {check := "lint_suite", fixture := "testdata/chain/B-91/plant-at-missing", target := "lint", key := "input_missing:--at"},
    {check := "lint_suite", fixture := "testdata/chain/B-91/plant-authority-schema", target := "lint", key := "input_malformed:policy/AUTHORITY.toml"},
    -- ADAPT E-e: the same two exemption rows in both orders give the same key.
    {check := "lint_suite", fixture := "testdata/chain/B-91/plant-exempt-order-a", target := "lint", key := "exempt_unapproved:L-DEAD:Elements.BookI.Prop1.unusedHelper"},
    {check := "lint_suite", fixture := "testdata/chain/B-91/plant-exempt-order-b", target := "lint", key := "exempt_unapproved:L-DEAD:Elements.BookI.Prop1.unusedHelper"},
    {check := "lint_suite", fixture := "testdata/chain/B-91/plant-missing-required", target := "lint", key := "input_missing:policy/LINT-REQUIRED.toml"},
    {check := "lint_suite", fixture := "testdata/chain/B-91/plant-missing-catalogue", target := "lint", key := "input_missing:policy/LINT-CATALOGUE.toml"},
    {check := "lint_suite", fixture := "testdata/chain/B-91/plant-missing-exempt", target := "lint", key := "input_missing:policy/LINT-EXEMPT.tsv"},
    {check := "lint_suite", fixture := "testdata/chain/B-91/plant-missing-authority", target := "lint", key := "input_missing:policy/AUTHORITY.toml"},
    {check := "lint_suite", fixture := "testdata/chain/B-91/plant-empty-required", target := "lint", key := "input_empty:policy/LINT-REQUIRED.toml"},
    {check := "lint_suite", fixture := "testdata/chain/B-91/plant-malformed-required", target := "lint", key := "input_malformed:policy/LINT-REQUIRED.toml"},
    {check := "lint_suite", fixture := "testdata/chain/B-91/plant-malformed-catalogue", target := "lint", key := "input_malformed:policy/LINT-CATALOGUE.toml"},
    {check := "lint_suite", fixture := "testdata/chain/B-91/plant-malformed-exempt", target := "lint", key := "input_malformed:policy/LINT-EXEMPT.tsv"},
    {check := "lint_suite", fixture := "testdata/chain/B-91/plant-unreadable-required", target := "lint", key := "input_unreadable:policy/LINT-REQUIRED.toml"},
    {check := "lint_suite", fixture := "testdata/chain/B-91/plant-unresolved", target := "lint", key := "linter_unresolved:L-DEAD"}
  ],
  inputs := #["lakefile.lean", "lake-manifest.json", "every staged Lean file", "lakefile.toml", "lean-toolchain", "Lint/CATALOGUE.toml", "Lint/fixtures/*.lean", "--policy:LINT-REQUIRED.toml", "--policy:LINT-EXEMPT.tsv", "--policy:AUTHORITY.toml", "--at"],
  causes := #["rule_missing", "linter_unresolved", "fixture_misclassified", "skipped", "lint_failed", "findings_hidden", "tree_mismatch", "finding", "exempt_unapproved", "exempt_stale"],
  cores := #[("lint_suite", .global core)]
}
end V1.Controls.B91

/-! ## Adapter -/
