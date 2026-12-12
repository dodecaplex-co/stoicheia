import V1.Common
import Fidelity.Scan
-- bz begin
import V1.BookZero
-- bz end

namespace V1

def cjOpts : Base.Json.Opts :=
  { ascii := false, sortKeys := true, itemSep := ",", keySep := ":" }

def cjBytes (v : Base.Value) : Except String ByteArray :=
  match Base.Json.dumpBytes v cjOpts with
  | .ok b => .ok b
  | .error e => .error s!"canonical JSON encode error ({e.name}): {e.text}"

def cjDigest (v : Base.Value) : Except String String :=
  return Base.Sha256.digest (← cjBytes v)

private def isAsciiWs (c : Char) : Bool :=
  c == ' ' || c == '\t' || c == '\r' || c == '\n'

def wsCollapse (s : String) : String := Id.run do
  let mut out : Array Char := #[]
  let mut inWs := false
  let mut started := false
  for c in s.toList do
    if isAsciiWs c then
      if started then inWs := true
    else
      if inWs then out := out.push ' '
      out := out.push c
      inWs := false
      started := true
  return String.ofList out.toList

def bytesLT (a b : ByteArray) : Bool := Id.run do
  let n := min a.size b.size
  for i in [:n] do
    if a[i]! != b[i]! then
      return a[i]!.toNat < b[i]!.toNat
  return a.size < b.size

def pad3 (n : Nat) : String :=
  if n < 10 then "00" ++ toString n
  else if n < 100 then "0" ++ toString n
  else toString n

private def rsplitDot? (s : String) : Option String := Id.run do
  let cs := s.toList.toArray
  let mut idx := cs.size
  while idx > 0 do
    idx := idx - 1
    if cs[idx]! == '.' then
      return some (String.ofList (cs.extract 0 idx).toList)
  return none

private def dirBaseSplit (rel : String) : String × String := Id.run do
  let cs := rel.toList.toArray
  let mut idx := cs.size
  while idx > 0 do
    idx := idx - 1
    if cs[idx]! == '/' then
      let d := String.ofList (cs.extract 0 idx).toList
      let b := String.ofList (cs.extract (idx + 1) cs.size).toList
      return (d, b)
  return ("", rel)

private partial def globMatchList (pat name : List Char) : Bool :=
  match pat, name with
  | [], [] => true
  | '*' :: pRest, _ =>
    globMatchList pRest name ||
      match name with
      | [] => false
      | _ :: nRest => globMatchList pat nRest
  | '?' :: pRest, _ :: nRest => globMatchList pRest nRest
  | p :: pRest, n :: nRest => p == n && globMatchList pRest nRest
  | _, _ => false

private def globMatch (pat name : String) : Bool :=
  globMatchList pat.toList name.toList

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
        else out := out.push '\ufffd'; i := i + 1
      else if b0 >= 0xe0 && b0 <= 0xef && i + 2 < bytes.size then
        let b1 := bytes[i + 1]!.toNat; let b2 := bytes[i + 2]!.toNat
        if 0x80 <= b1 && b1 <= 0xbf && 0x80 <= b2 && b2 <= 0xbf then
          let cp := (b0 - 0xe0) * 4096 + (b1 - 0x80) * 64 + (b2 - 0x80)
          if cp >= 0x800 && !(0xd800 <= cp && cp <= 0xdfff) then
            out := out.push (Char.ofNat cp); i := i + 3
          else out := out.push '\ufffd'; i := i + 1
        else out := out.push '\ufffd'; i := i + 1
      else if b0 >= 0xf0 && b0 <= 0xf4 && i + 3 < bytes.size then
        let b1 := bytes[i + 1]!.toNat; let b2 := bytes[i + 2]!.toNat; let b3 := bytes[i + 3]!.toNat
        if 0x80 <= b1 && b1 <= 0xbf && 0x80 <= b2 && b2 <= 0xbf && 0x80 <= b3 && b3 <= 0xbf then
          let cp := (b0 - 0xf0) * 262144 + (b1 - 0x80) * 4096 + (b2 - 0x80) * 64 + (b3 - 0x80)
          if 0x10000 <= cp && cp <= 0x10ffff then
            out := out.push (Char.ofNat cp); i := i + 4
          else out := out.push '\ufffd'; i := i + 1
        else out := out.push '\ufffd'; i := i + 1
      else out := out.push '\ufffd'; i := i + 1
    return String.ofList out.toList

private def htmlUnescape (s : String) : String := Id.run do
  let cs := s.toList.toArray
  let mut out : Array Char := #[]
  let mut i := 0
  while i < cs.size do
    if cs[i]! == '&' then
      let mut j := i + 1
      while j < cs.size && j - i <= 12 && cs[j]! != ';' && cs[j]! != '&' do
        j := j + 1
      if j < cs.size && cs[j]! == ';' then
        let entity := String.ofList (cs.extract (i + 1) j).toList
        let decoded? : Option String :=
          if entity == "amp" then some "&"
          else if entity == "lt" then some "<"
          else if entity == "gt" then some ">"
          else if entity == "quot" then some "\""
          else if entity == "apos" then some "'"
          else if entity == "nbsp" then some "\u00a0"
          else if entity.startsWith "#x" || entity.startsWith "#X" then
            let hex := String.ofList (entity.toList.drop 2)
            let val? := hex.toList.foldl (fun acc c => do
              let v ← acc
              let d ← Base.Json.hexVal c.toNat
              pure (v * 16 + d)) (some 0)
            val?.map fun n => if n > 0 && n <= 0x10ffff then String.singleton (Char.ofNat n) else ""
          else if entity.startsWith "#" then
            let dec := String.ofList (entity.toList.drop 1)
            dec.toNat?.map fun n => if n > 0 && n <= 0x10ffff then String.singleton (Char.ofNat n) else ""
          else none
        if let some d := decoded? then
          if !d.isEmpty then
            for c in d.toList do out := out.push c
            i := j + 1
            continue
    out := out.push cs[i]!
    i := i + 1
  return String.ofList out.toList

private def collapseMultiSpaces (s : String) : String := Id.run do
  let mut out : Array Char := #[]
  let mut prevSpace := false
  for c in s.toList do
    if c == ' ' then
      if !prevSpace then out := out.push ' '
      prevSpace := true
    else
      out := out.push c
      prevSpace := false
  return String.ofList out.toList

private def escapeLeanStr (s : String) : String :=
  (s.replace "\\" "\\\\").replace "\"" "\\\""

-- bz begin
def mkGraphDumpSource (outPath : System.FilePath) (testTag : String := "") : String := String.intercalate "\n" [
-- bz end
  "import Lean",
  "import Elements",
  "open Lean Meta",
  "def kindOf : ConstantInfo → String",
  "  | .axiomInfo _ => \"axiom\" | .defnInfo _ => \"def\" | .thmInfo _ => \"theorem\"",
  "  | .opaqueInfo _ => \"opaque\" | .quotInfo _ => \"quot\" | .inductInfo _ => \"inductive\"",
  "  | .ctorInfo _ => \"ctor\" | .recInfo _ => \"rec\"",
  "def printOptions (o : Options) : Options :=",
  "  o |>.setBool `pp.notation false |>.setBool `pp.fullNames true",
  "    |>.setBool `pp.funBinderTypes true |>.setBool `pp.fieldNotation false",
-- bz begin
  "    |>.setBool `pp.structureInstances false |>.set `format.width (100000 : Nat)",
  "    |>.setBool `pp.explicit true |>.setBool `pp.universes true",
  "    |>.setBool `pp.proofs true |>.setBool `pp.coercions false |>.setBool `pp.deepTerms true",
  "    |>.set `pp.maxSteps (100000000 : Nat)",
-- bz end
-- bz begin
  "def oneLine (s : String) : String := s.replace \"\\n\" \" \"",
-- bz end
  "def strs (a : Array Name) : Json :=",
  "  Json.arr ((a.map toString).qsort (· < ·) |>.map Json.str)",
  "#eval show MetaM Unit from do",
  "  let env ← getEnv",
  "  let mut rows : Array Json := #[]",
  "  for (n, ci) in env.constants.map₁.toList do",
  "    let some idx := env.getModuleIdxFor? n | continue",
  "    let mod := env.header.moduleNames[idx.toNat]!",
  "    unless (`Elements).isPrefixOf mod do continue",
  "    let tyU := ci.type.getUsedConstants",
  "    let mut vU : Array Name := #[]",
  "    if let some v := ci.value? (allowOpaque := true) then vU := v.getUsedConstants",
  "    if let .inductInfo v := ci then vU := vU ++ v.ctors.toArray",
  "    if let .ctorInfo v := ci then vU := vU.push v.induct",
  "    let rng ← findDeclarationRanges? n",
  "    let doc ← findDocString? env n",
  "    let kind := kindOf ci",
  "    let mut fields : List (String × Json) :=",
  "      [(\"name\", Json.str n.toString), (\"kind\", Json.str kind), (\"module\", Json.str mod.toString),",
  "       (\"type_uses\", strs tyU), (\"value_uses\", strs vU)]",
  "    if let some r := rng then",
  "      fields := fields ++ [(\"range\", Json.arr #[Json.num r.range.pos.line, Json.num r.range.endPos.line])]",
-- bz begin
  "    let zero := (`Elements.Foundations).isPrefixOf mod || (`Elements.Figure).isPrefixOf mod",
  "    if !zero then",
  "      if let some d := doc then fields := fields ++ [(\"doc\", Json.str d)]",
  "    if rng.isSome then",
  "      let s ← withOptions printOptions do return oneLine ((← ppExpr ci.type).pretty 100000)",
  s!"      fields := fields ++ [(\"type\", Json.str (s ++ \"{escapeLeanStr testTag}\"))]",
  "      if kind == \"def\" || (kind == \"theorem\" && (`Elements.BookI).isPrefixOf mod) then",
  "        if let some v := ci.value? (allowOpaque := true) then",
  "          let s ← withOptions printOptions do return oneLine ((← ppExpr v).pretty 100000)",
  "          fields := fields ++ [(\"value\", Json.str s)]",
  "      if let .inductInfo v := ci then",
  "        let mut types : Array Json := #[]",
  "        for ctor in v.ctors do",
  "          let c ← getConstInfo ctor",
  "          let s ← withOptions printOptions do return oneLine ((← ppExpr c.type).pretty 100000)",
  "          types := types.push (Json.str s)",
  "        fields := fields ++ [(\"value\", Json.arr types)]",
-- bz end
  "    rows := rows.push (Json.mkObj fields)",
  s!"  IO.FS.writeFile \"{escapeLeanStr outPath.toString}\" ((Json.arr rows).compress ++ \"\\n\")"
]

-- bz begin
def loadFactsAndGraph (tree work : System.FilePath) (graphTestTag? : Option String := none) :
    IO (Except String (Base.Value × Base.Value)) := do
  -- Derived outputs are always recomputed by this checker, including after a port.
  for rel in #[".v1-lean-hash", ".v1-graph.json", "facts.json"] do
    if ← isRegularFile (work / rel) then IO.FS.removeFile (work / rel)
  syncTreeToWork tree work checkerRootSkipDirs true
  let factsPath := work / "facts.json"
  let graphPath := work / ".v1-graph.json"
  -- sync may copy a shipped facts.json; it is not a computation of this run.
  if ← isRegularFile factsPath then IO.FS.removeFile factsPath
  let lake ← resolveTool "lake"
  let env := (← toolEnv) ++ #[("LEAN_PATH", none), ("LEAN_SRC_PATH", none)]
  do
      let buildLimit ← resolveStepTimeoutMs "build"
      let bRes ← runProcTimed lake #["build"] (some work) env (some buildLimit)
      if bRes.timedOut then
        return .error "timeout:build: lake build exceeded time limit while computing read sets"
      if bRes.exitCode != 0 then
        return .error s!"lake build failed while computing read sets:\n{bRes.stdout}\n{bRes.stderr}"
      let factsLimit ← resolveStepTimeoutMs "facts"
      let fRes ← runProcTimed lake #["env", "lean", "Certificate/Facts.lean"] (some work) env (some factsLimit)
      if fRes.timedOut then
        return .error "timeout:facts: Certificate/Facts.lean exceeded time limit"
      if fRes.exitCode != 0 then
        return .error s!"Certificate/Facts.lean failed:\n{fRes.stdout}\n{fRes.stderr}"
      let resolvedWork ← IO.FS.realPath work
      let absGraph := resolvedWork / ".v1-graph.json"
      let absProbe := resolvedWork / ".v1-graph-dump.lean"
      let tag := graphTestTag?.getD ""
      IO.FS.writeFile absProbe (mkGraphDumpSource absGraph tag)
      let auditLimit ← resolveStepTimeoutMs "env_audit"
      let gRes ← runProcTimed lake #["env", "lean", absProbe.toString] (some work) env (some auditLimit)
      try IO.FS.removeFile absProbe catch _ => pure ()
      if gRes.timedOut then
        return .error "timeout:env_audit: graph walk exceeded time limit"
      if gRes.exitCode != 0 then
        return .error s!"graph walk failed:\n{gRes.stdout}\n{gRes.stderr}"
  let fTxt ← match ← readUtf8File factsPath with | .ok s => pure s | .error e => return .error e
  let gTxt ← match ← readUtf8File graphPath with | .ok s => pure s | .error e => return .error e
  let fJson ← match parseJsonStr fTxt with | .ok j => pure j | .error e => return .error e
  let gJson ← match parseJsonStr gTxt with | .ok j => pure j | .error e => return .error e
  return .ok (fJson, gJson)
-- bz end

structure GraphNode where
  name : String
  kind : String
  module : String
  typeUses : Array String
  valueUses : Array String
  range? : Option (Nat × Nat)
  typeStr : String
-- bz begin
  value : Base.Value := .null
-- bz end
  deriving Inhabited

def parseGraphMap (gArr : Base.Value) : Except String (Std.HashMap String GraphNode) := do
  let some rows := valList? gArr | throw "graph.json is not a JSON array"
  let mut m : Std.HashMap String GraphNode := {}
  for row in rows do
    let name := (valFieldStr? row "name").getD ""
    let kind := (valFieldStr? row "kind").getD ""
    let mod := (valFieldStr? row "module").getD ""
    let tyU := (valField? row "type_uses" >>= valList?).getD #[] |>.filterMap valStr?
    let vU := (valField? row "value_uses" >>= valList?).getD #[] |>.filterMap valStr?
    let rng? := match valField? row "range" >>= valList? with
      | some xs =>
        if xs.size == 2 then
          match Base.Value.integer? xs[0]!, Base.Value.integer? xs[1]! with
          | some a, some b => some (a.toNat, b.toNat)
          | _, _ => none
        else none
      | none => none
    let tyStr := (valFieldStr? row "type").getD ""
    if !name.isEmpty then
-- bz begin
      m := m.insert name ⟨name, kind, mod, tyU, vU, rng?, tyStr, (valField? row "value").getD .null⟩
-- bz end
  return m

private def ownerOf (name : String) (g : Std.HashMap String GraphNode) : Option String := Id.run do
  let mut n := name
  let mut found := false
  while !found do
    if let some r := g[n]? then
      if r.range?.isSome then
        found := true; break
    match rsplitDot? n with
    | some p => n := p
    | none => return none
  let mut cur := n
  while true do
    let some p := rsplitDot? cur | break
    let some r := g[cur]? | break
    let some pr := g[p]? | break
    match pr.range?, r.range? with
    | some (pa, pb), some (a, b) =>
      if pr.module == r.module && pa <= a && b <= pb then
        cur := p
      else break
    | _, _ => break
  return some cur

private def moduleFile (mod : String) : String :=
  mod.replace "." "/" ++ ".lean"

private def isBookModule (mod : String) : Bool :=
  mod.startsWith "Elements.BookI." || mod.startsWith "Elements.BookII." || mod.startsWith "Elements.BookIII."

private def stripComments (src : String) : Except String String := do
  let sc ← Fidelity.scan src
  let a := Fidelity.chars src
  let mut out := ""
  let mut last := 0
  for (i, j) in sc.comments do
    if i >= last && !Fidelity.starts a i "/--" then
      out := out ++ Fidelity.slice a last i ++ " "
      last := j
  out := out ++ Fidelity.slice a last a.size
  return out

private def extractDocstrings (src : String) : Except String (Array String) := do
  let sc ← Fidelity.scan src
  let a := Fidelity.chars src
  let mut out := #[]
  for (i, j) in sc.comments do
    if Fidelity.starts a i "/--" && j >= i + 5 && Fidelity.starts a (j - 2) "-/" then
      out := out.push (wsCollapse (Fidelity.slice a (i + 3) (j - 2)))
  return out

private def spanText? (tree : System.FilePath) (mod : String) (a b : Nat) : IO (Option String) := do
  let rel := moduleFile mod
  if !(← isRegularFile (tree / rel)) then return none
  match ← readUtf8File (tree / rel) with
  | .error _ => return none
  | .ok src =>
    if a == 0 || b < a then return none
    let lines := (src.splitOn "\n").toArray
    return some (String.intercalate "\n" (lines.extract (a - 1) (min b lines.size)).toList)

-- bz begin
structure Exclusion where
  id : String
  target : String
  keys : Array String := #[]
  linePrefix : String := ""
  units : Option (Array String) := none
  active : Bool := true
  kind : String := ""
  boundBy : String := ""
  deriving Inhabited

/-- The semantic page form of R626.6. Exclusions have no implicit defaults. -/
def semanticPageProjects : Array Exclusion :=
  #["anchor_to_name", "rests_on_doc", "rests_on_marks"].map fun kind =>
    { id := "R626.6", target := "page", kind, boundBy := "E13" }

def Exclusion.applies (e : Exclusion) (unit : String) : Bool :=
  e.active && (e.units.all (·.contains unit))

def eraseReadPath (value : Base.Value) (path : List String) : Base.Value :=
  match path, value with
  | [], _ => value
  | [key], .dict ps => .dict (ps.filter fun p => Base.text p.1 != key)
  | key :: rest, .dict ps => .dict (ps.map fun (k, v) =>
      (k, if Base.text k == key then eraseReadPath v rest else v))
  | _, _ => value

partial def opaqueTomlScalar (v : Base.Value) : Bool :=
  match v with
  | .null => true
  | .dict ps => ps.any (fun p => opaqueTomlScalar p.2)
  | .list xs => xs.any opaqueTomlScalar
  | _ => false

def recordValueProjection (excl : Array Exclusion) (unit : String) (doc : Base.Value) : Base.Value := Id.run do
  let mut value := doc
  for e in excl do
    if e.target == "record" && e.applies unit && e.kind.isEmpty then
      for k in e.keys do value := eraseReadPath value (k.splitOn ".")
  return value

def recordTextForm (excl : Array Exclusion) (unit src : String) : Except String String := do
  let doc ← parseTomlStr src
  if (valDict? doc).isNone then throw "record TOML is not a table"
  let value := recordValueProjection excl unit doc
  -- The shared TOML reader represents datetime/time scalars as null. Never admit two
  -- distinct unexcluded dates under that lossy representation.
  if opaqueTomlScalar value then throw "unexcluded TOML datetime/time scalar is not representable by the read form"
  cjDigest value

def parseNormalization (src : String) : Except String (Array Exclusion) := do
  let doc ← parseTomlStr src
  let some fields := valDict? doc | throw "normalization policy is not a table"
  if valFieldStr? doc "schema" != some "stoicheia.normalization/1" ||
      fields.any (fun p => !#["schema", "exclude", "project"].contains p.1) then throw "normalization schema"
  if (valField? doc "exclude").isNone && (valField? doc "project").isNone then
    throw "declare the expected exclusion/project set explicitly"
  let strings := fun (v : Base.Value) => do
    let some xs := valList? v | Except.error "expected string array"
    let some ss := xs.mapM valStr? | Except.error "non-string array member"
    if ss.any String.isEmpty || (ss.foldl (fun acc s => if acc.contains s then acc else acc.push s) #[]).size != ss.size then
      throw "empty or duplicate array member"
    pure ss
  let mut out := #[]
  let mut seen : Std.HashSet String := {}
  for table in #["exclude", "project"] do
    let rows ← match valField? doc table with
      | none => pure #[]
      | some v => match valList? v with | some xs => pure xs | none => throw "normalization rows must be an array"
    for row in rows do
      let some ps := valDict? row | throw "normalization row is not a table"
      let allowed := if table == "exclude" then #["id", "target", "keys", "line_prefix", "units", "status"]
        else #["id", "target", "kind", "bound_by", "units", "status"]
      if ps.any (fun p => !allowed.contains p.1) then throw "unknown normalization field"
      let id := (valFieldStr? row "id").getD ""
      let target := (valFieldStr? row "target").getD ""
      let status := (valFieldStr? row "status").getD ""
      if id.isEmpty || id.toList.any (fun c => c.isWhitespace || c == ':') ||
          !#["record", "page"].contains target || !#["active", "retired"].contains status then throw "invalid normalization identity/target/status"
      let units ← match valField? row "units" with
        | none => if table == "project" then pure none else throw "exclusion needs units"
        | some (.str s) => if Base.text s == "*" then pure none else throw "units string must be *"
        | some v =>
          let ss ← strings v
          if ss.isEmpty || ss.any (fun s => !s.startsWith "I." ||
              !((String.ofList (s.toList.drop 2)).toNat?).any (fun n => 1 <= n && n <= 48)) then throw "invalid unit roster"
          pure (some ss)
      let mut e : Exclusion := { id, target, units, active := status == "active" }
      if table == "project" then
        let kind := (valFieldStr? row "kind").getD ""
        let boundBy := (valFieldStr? row "bound_by").getD ""
        if target != "page" || !#["anchor_to_name", "rests_on_doc", "rests_on_marks"].contains kind ||
            boundBy.isEmpty || boundBy.toList.any Char.isWhitespace then throw "invalid projection"
        e := { e with kind, boundBy }
      else if target == "record" then
        if (valField? row "line_prefix").isSome then throw "record exclusion has line_prefix"
        let some v := valField? row "keys" | throw "record exclusion lacks keys"
        let ks ← strings v
        if ks.isEmpty || ks.any (fun k => (k.splitOn ".").any (fun s => s.isEmpty || s.toList.any (fun c => !(c.isAlphanum || c == '_' || c == '-')))) then
          throw "invalid record key path"
        e := { e with keys := ks }
      else
        if (valField? row "keys").isSome then throw "page exclusion has keys"
        let pref := (valFieldStr? row "line_prefix").getD ""
        if pref.isEmpty || pref.contains '\n' || pref.contains '\r' then throw "invalid page line prefix"
        e := { e with linePrefix := pref }
      let signature := String.intercalate "\t" [e.id, e.target, e.kind, String.intercalate "," (sortStrs e.keys).toList,
        e.linePrefix, String.intercalate "," (sortStrs (e.units.getD #[])).toList]
      if seen.contains signature then throw "duplicate normalization row"
      seen := seen.insert signature
      out := out.push e
  return out

def loadNormalization (policy : System.FilePath) : IO (Except String (Array Exclusion)) := do
  match ← readUtf8File (policy / "NORMALIZATION.toml") with
  | .error e => return .error e
  | .ok s => return parseNormalization s

structure PageProjection where
  owned : Array String := #[]
  ranges : Array GraphNode := #[]
  deriving Inhabited

def pageProjection (u : BookIUnit) (g : Std.HashMap String GraphNode) : PageProjection :=
  { owned := ownedLean u, ranges := g.toArray.map (·.2) }

/-- Review 2, hole 1 (R626.6: a unit read binds a Book Zero theorem's statement, never its
    proof). Pairs the code lines of a not-owned Lean file with its retained copy, as 1-based
    line numbers. Equal code forms pair line for line. Otherwise the two forms may differ in one
    run of code lines only, and that run must lie inside one declaration range of the current
    graph (a proof edit): the equal lines before and after the run pair as before, and the
    run's last lines pair with each other. Any other difference pairs nothing (fail closed). -/
def alignCodeLines (a b : Array String) (spans : Array (Nat × Nat)) :
    Option (Array Nat × Array Nat) := Id.run do
  let ai := (Array.range a.size).filter (fun i => !a[i]!.isEmpty)
  let bi := (Array.range b.size).filter (fun i => !b[i]!.isEmpty)
  let ca := ai.map (a[·]!)
  let cb := bi.map (b[·]!)
  if ca == cb then return some (ai.map (· + 1), bi.map (· + 1))
  let n := ca.size
  let m := cb.size
  let mut p := 0
  while p < n && p < m && ca[p]! == cb[p]! do
    p := p + 1
  let mut s := 0
  while p + s < n && p + s < m && ca[n - 1 - s]! == cb[m - 1 - s]! do
    s := s + 1
  let inside := fun (lo hi : Nat) => spans.any (fun (x, y) => x <= lo && hi <= y)
  -- The changed run: current code lines p .. n-s-1, retained p .. m-s-1 (one of them may be
  -- empty: lines inserted or deleted inside the declaration).
  let ok : Bool :=
    if p + s < n then inside (ai[p]! + 1) (ai[n - 1 - s]! + 1)
    else 0 < p && p < n && inside (ai[p - 1]! + 1) (ai[p]! + 1)
  if !ok then return none
  let mut cur := ai.extract 0 p
  let mut ret := bi.extract 0 p
  if p + s < n && p + s < m then
    cur := cur.push ai[n - 1 - s]!
    ret := ret.push bi[m - 1 - s]!
  cur := cur ++ ai.extract (n - s) n
  ret := ret ++ bi.extract (m - s) m
  return some (cur.map (· + 1), ret.map (· + 1))

/-- Retained folders can have earlier comment line numbers. Equal token/layout forms give
    an order-preserving map of code lines; align ranges through that map. A code form changed
    outside one declaration (`alignCodeLines`) or an unavailable captured source supplies no
    inferred range (fail closed).
    This uses the same scanner, rather than lexing declarations a second time. -/
def capturedPageProjection (tree repo : System.FilePath) (u : BookIUnit)
    (g : Std.HashMap String GraphNode) : IO PageProjection := do
  let mut files : Std.HashMap String (Array Nat × Array Nat) := {}
  for (_, row) in g do
    let rel := row.module.replace "." "/" ++ ".lean"
    if files.contains rel || !notOwnedBy u rel then continue
    let current ← readUtf8File (tree / rel)
    let captured ← readUtf8File (repo / rel)
    let .ok current := current | continue
    let .ok captured := captured | continue
    let form := fun src => ((blank false false false src).toOption.getD src).splitOn "\n" |>.toArray
    let spans := g.toArray.filterMap fun kv =>
      if kv.2.module.replace "." "/" ++ ".lean" == rel then kv.2.range? else none
    let some pairs := alignCodeLines (form current) (form captured) spans | continue
    files := files.insert rel pairs
  let mut ranges := #[]
  for (_, row) in g do
    let rel := row.module.replace "." "/" ++ ".lean"
    if !notOwnedBy u rel then continue
    let some (a, b) := row.range? | continue
    let some (current, captured) := files[rel]? | continue
    let hits := (Array.range current.size).filter fun i => a <= current[i]! && current[i]! <= b
    if hits.isEmpty then continue
    let first := hits[0]!
    let last := hits.back!
    let start := if first == 0 then 1 else captured[first - 1]! + 1
    ranges := ranges.push { row with range? := some (start, captured[last]!) }
  return { owned := ownedLean u, ranges }

structure PageLeanLink where
  start : Nat
  stop : Nat
  target : String
  file : String
  anchor : String
  deriving Inhabited

/-- Positions are character positions in Markdown, used only to construct the projection.
    No position enters a read-set key. All users share this recognizer. -/
def pageLeanLinks (line : String) : Array PageLeanLink := Id.run do
  let a := line.toList.toArray
  let mut out := #[]
  let mut i := 0
  while i < a.size do
    if a[i]! != '[' then i := i + 1; continue
    let mut close := i + 1
    while close < a.size && a[close]! != ']' do close := close + 1
    if close + 1 >= a.size || a[close + 1]! != '(' then i := i + 1; continue
    let mut stop := close + 2
    while stop < a.size && a[stop]! != ')' do stop := stop + 1
    if stop == a.size then i := i + 1; continue
    let target := String.ofList (a.extract (close + 2) stop).toList
    let parts := target.splitOn "#"
    let mut file := parts.headD ""
    while file.startsWith "../" do file := String.ofList (file.toList.drop 3)
    if file.startsWith "./" then file := String.ofList (file.toList.drop 2)
    if file.startsWith "Elements/" && file.endsWith ".lean" && parts.length <= 2 then
      out := out.push ⟨i, stop + 1, target, file, parts[1]?.getD ""⟩
    i := stop + 1
  return out

def PageProjection.notOwned (p : PageProjection) (file : String) : Bool :=
  file.startsWith "Elements/" && file.endsWith ".lean" && !p.owned.contains file

def declarationAt (p : PageProjection) (file : String) (line : Nat) : Option String :=
  let hits := p.ranges.filter fun r => moduleFile r.module == file &&
    r.range?.any (fun (a, b) => a <= line && line <= b)
  let hits := hits.qsort fun a b =>
    let ar := a.range?.getD (0, 0)
    let br := b.range?.getD (0, 0)
    if ar.2 - ar.1 == br.2 - br.1 then a.name < b.name else ar.2 - ar.1 < br.2 - br.1
  (hits[0]?).map (·.name)

private def enabledProject (excl : Array Exclusion) (unit kind : String) : Bool :=
  excl.any fun e => e.target == "page" && e.kind == kind && e.applies unit

private def projectAnchors (p : PageProjection) (line : String) : String := Id.run do
  let a := line.toList.toArray
  let mut out := ""
  let mut last := 0
  for link in pageLeanLinks line do
    if !p.notOwned link.file || !link.anchor.startsWith "L" then continue
    let ns := String.ofList ((link.anchor.toList.drop 1).takeWhile Char.isDigit)
    let some n := ns.toNat? | continue
    let tail := String.ofList (link.anchor.toList.drop (1 + ns.length))
    if !tail.isEmpty && !(tail.startsWith "-L" && (String.ofList (tail.toList.drop 2)).toNat?.isSome) then continue
    let some name := declarationAt p link.file n | continue
    let newTarget := (link.target.splitOn "#").headD "" ++ "#" ++ name
    let targetStart := link.stop - 1 - link.target.length
    out := out ++ String.ofList (a.extract last targetStart).toList ++ newTarget ++ ")"
    last := link.stop
  return out ++ String.ofList (a.extract last a.size).toList

/-- Length of the generator's optional summary after a run of lemma links. Shared
    with B-37 so its authorization witness covers exactly the projected bytes. -/
def lemmaCountTailLength (tail : String) : Option Nat := do
  if !tail.startsWith " and " then none else do
    let rest := tail.toList.drop 5
    let digits := rest.takeWhile Char.isDigit
    if digits.isEmpty then none else do
      let after := String.ofList (rest.drop digits.length)
      let suffix ← if after.startsWith " other lemmas" then some 13
        else if after.startsWith " other lemma" then some 12 else none
      if (after.toList.drop suffix).head?.any (fun c => c.isAlphanum || c == '_') then none
      else return 5 + digits.length + suffix

private def projectMarkRuns (p : PageProjection) (marks : String) : String := Id.run do
  let a := marks.toList.toArray
  let mut out := ""
  let mut last := 0
  let mut previous := false
  for link in pageLeanLinks marks do
    let between := String.ofList (a.extract last link.start).toList
    if p.notOwned link.file then
      if !(previous && #[", ", " and ", ", and "].contains between) then
        out := out ++ between ++ "<bz>"
      last := link.stop
      previous := true
    else
      out := out ++ String.ofList (a.extract last link.stop).toList
      last := link.stop
      previous := false
  let tail := String.ofList (a.extract last a.size).toList
  if previous then
    if let some width := lemmaCountTailLength tail then
      return out ++ String.ofList (tail.toList.drop width)
  return out ++ tail

def pageTextForm (excl : Array Exclusion) (proj : PageProjection) (unit src : String) : String := Id.run do
  let mut out := #[]
  let mut rests := false
  for raw in src.splitOn "\n" do
    if excl.any (fun e => e.target == "page" && e.kind.isEmpty && e.applies unit &&
        !e.linePrefix.isEmpty && raw.startsWith e.linePrefix) then continue
    if raw.startsWith "## " then rests := (trimStr raw == "## What it rests on")
    let mut line := raw
    if rests && line.startsWith "- " then
      let links := pageLeanLinks line
      if let some first := links[0]? then
        if proj.notOwned first.file then
          let a := line.toList.toArray
          let mut colon := first.stop
          while colon + 1 < a.size && !(a[colon]! == ':' && a[colon + 1]! == ' ') do colon := colon + 1
          if colon + 1 < a.size then
            let marks := String.ofList (a.extract first.stop colon).toList
            let marks := if enabledProject excl unit "rests_on_marks" then projectMarkRuns proj marks else marks
            let doc := if enabledProject excl unit "rests_on_doc" then "<bz-doc>" else String.ofList (a.extract (colon + 2) a.size).toList
            line := String.ofList (a.extract 0 first.stop).toList ++ marks ++ ": " ++ doc
    if enabledProject excl unit "anchor_to_name" then line := projectAnchors proj line
    out := out.push line
  return String.intercalate "\n" out.toList

def pageFormDigest (excl : Array Exclusion) (proj : PageProjection) (unit : String) (raw : ByteArray) : Except String String := do
  let some src := String.fromUTF8? raw | throw "page file is not valid UTF-8"
  return Base.Sha256.digest (pageTextForm excl proj unit src).toUTF8
-- bz end

private def stripLineField (v : Base.Value) : Base.Value :=
  match v with
  | .dict ps => .dict (ps.filter fun p => Base.text p.1 != "line")
  | other => other

private def factFields : Array String := #[
  "ref", "name", "kind", "of", "attached", "status", "statement", "enunciation",
  "cites", "axioms", "common_notions", "direct_axioms", "own_axioms", "inherited",
  "lean_foundations", "shared_steps", "cited_laws"
]

-- bz begin
def factFormDigest (u : BookIUnit) (entry : Base.Value) : Except String String := do
-- bz end
  let mut out : Array (Base.Str × Base.Value) := #[]
  for k in factFields do
    let some v := valField? entry k | continue
    let transformed :=
      if k == "inherited" then
        match v with
        | .dict ps => .dict (ps.map fun (ax, itemsVal) =>
            match itemsVal with
-- bz begin
            | .list xs => (ax, .list ((xs.filter fun item =>
                !(valFieldStr? item "file").any (notOwnedBy u)).map stripLineField))
-- bz end
            | _ => (ax, itemsVal))
        | _ => v
      else if k == "shared_steps" then
        match v with
        | .list xs => .list (xs.map stripLineField)
        | _ => v
      else if k == "cited_laws" then
        match v with
        | .list laws => .list (laws.map fun law =>
            match law with
            | .dict lps =>
              let lps' := match lps.findIdx? (fun p => Base.text p.1 == "proofs") with
                | some idx =>
                  let (pk, pv) := lps[idx]!
                  let pv' := match pv with | .list prs => .list (prs.map stripLineField) | _ => pv
                  lps.set! idx (pk, pv')
                | none =>
                  let hasProofs := lps.any (fun p => Base.text p.1 == "proofs")
                  if hasProofs then lps else lps.push (Base.str "proofs", .list #[])
              .dict lps'
            | _ => law)
        | _ => v
      else v
    out := out.push (Base.str k, transformed)
  cjDigest (.dict out)

-- bz begin
def citedFormDigest (entry : Base.Value) : Except String String :=
  cjDigest (.dict #[(Base.str "statement", Base.vs ((valFieldStr? entry "statement").getD ""))])

def factsManifestProjection (u : BookIUnit) (keys : Array String) (json : Base.Value) :
    Except String (Std.HashMap String String) := do
  let some props := valField? json "propositions" >>= valList? | throw "facts lack propositions"
  let mut out : Std.HashMap String String := {}
  for key in keys do
    let [kind, ref] := key.splitOn ":" | continue
    if kind != "facts" && kind != "cited" then continue
    let hits := props.filter (fun e => valFieldStr? e "ref" == some ref)
    if hits.size != 1 then throw "facts lack a unique bound reference"
    let sha ← if kind == "facts" then factFormDigest u hits[0]! else citedFormDigest hits[0]!
    out := out.insert key sha
  return out

-- bz end
private def sourcePagesRx : Base.Regex.Pattern :=
  Base.Regex.const "vol\\. (\\d) \\(Cambridge, 1908\\), pp?\\. (\\d+)(?:[–-](\\d+))?; scan lea(?:f|ves) n(\\d+)"

private def citePagesRx : Base.Regex.Pattern :=
  Base.Regex.const "vol\\.\\s*(\\d+)\\s*(?:\\([^)]*\\))?,\\s*pp?\\.\\s*(\\d+)(?:\\s*[–-]\\s*(\\d+))?((?:\\s*(?:,|and)\\s*\\d+(?:\\s*[–-]\\s*\\d+)?)*)"

/-- W01: the existing source-header parser, exposed without changing the reads CLI's interpretation. -/
def sourceHeaderPages? (txt : String) : Option (Nat × Nat × Nat) := do
  let first := (txt.splitOn "\n").headD ""
  let some (_, m) := Base.Regex.search sourcePagesRx (Base.str first) | none
  let some v := (m.caps[0]?.join).bind (fun s => (Base.text s).toNat?) | none
  let some p1 := (m.caps[1]?.join).bind (fun s => (Base.text s).toNat?) | none
  let p2 := ((m.caps[2]?.join).bind (fun s => (Base.text s).toNat?)).getD p1
  return (v, p1, p2)

private def sourcePages? (tree : System.FilePath) (n : Nat) : IO (Option (Nat × Nat × Nat)) := do
  let p := tree / s!"heath/I/{pad2 n}.md"
  if !(← isRegularFile p) then return none
  match ← readUtf8File p with
  | .error _ => return none
  | .ok txt => return sourceHeaderPages? txt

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

/-- The printed pages of Heath's volume 1 (Books I and II): pp. 1 to 428, as the store holds them
    (`heath-1908-pages/vol1/p001.png` to `p428.png`, and the OCR text of each). -/
def heathVol1Pages : Nat := 428

/-- Book I's texts (R622 item 13): the four texts of every Book I unit, the generated pages, the records' schema
    and terms, and the Lean of Book Zero and Book I (every file below these folders), and three files. -/
def bookITextDirs : Array String :=
  #["heath/I", "mishnah/I", "reading/I", "review", "book/I", "Elements/Foundations", "Elements/Figure",
    "Elements/BookI"]
def bookITextFiles : Array String := #["AXIOMS.md", "CERTIFICATE.md", "Elements/Companions.lean"]

/-- The pages a text cites, by `citePagesRx` (a range read to at most 12 pages past its first; the further page
    numbers after a comma or "and" one by one), as the unit rule always read its own texts. Every match begins
    at a "vol." of the text, so only those places are tried. -/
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

/-- The pages `AXIOMS.md` cites, by the same rule (job bzconfirm: BZ1's declared reference pages). -/
def axiomsCitedPages (txt : String) : Array (Nat × Nat) := citedPagesIn txt

/-- A unit's Heath pages (R622 item 13, 25 Nov 2026: U1 of the preview unit reads, where the page images a unit's
    texts named were too few for veto C in 38 of 38 reads). The same set for every unit: every printed page of
    volume 1 (pp. 1 to `heathVol1Pages`), and every page that Book I's texts cite, volume 2's among them. The old
    rule's pages (the unit's own pages, Euclid's first principles at vol. 1, pp. 153-155, the pages its own texts
    cite) all lie within it. `n`, `maxProp` and `ownTexts` are kept for the callers and no longer read. -/
private def heathPagesFor (tree : System.FilePath) (_n _maxProp : Nat) (_ownTexts : Array String) :
    IO (Array (Nat × Nat)) := do
  let mut set : Std.HashSet (Nat × Nat) := {}
  for p in [1 : heathVol1Pages + 1] do
    set := set.insert (1, p)
  let mut files : Array System.FilePath := #[]
  for d in bookITextDirs do
    if ← isPathDir (tree / d) then
      for f in ← (tree / d).walkDir do
        if ← isRegularFile f then files := files.push f
  for f in bookITextFiles do
    if ← isRegularFile (tree / f) then files := files.push (tree / f)
  for f in files do
    for vp in citedPagesIn (utf8Lossy (← IO.FS.readBinFile f)) do
      set := set.insert vp
  return set.toArray.qsort (fun a b => a.1 < b.1 || (a.1 == b.1 && a.2 < b.2))

def extractOverlapRefs (col1 : String) : Array String := Id.run do
  let cs := col1.toList.toArray
  let mut out : Array String := #[]
  let mut i := 0
  while i < cs.size do
    if cs[i]! == 'I' && (i == 0 || !cs[i - 1]!.isAlpha) then
      let mut j := i
      while j < cs.size && cs[j]! == 'I' do j := j + 1
      let romanLen := j - i
      if 1 <= romanLen && romanLen <= 3 && j + 1 < cs.size && cs[j]! == '.' && cs[j + 1]!.isDigit then
        let mut k := j + 1
        while k < cs.size && cs[k]!.isDigit do k := k + 1
        let ref := String.ofList (cs.extract i k).toList
        if !out.contains ref then out := out.push ref
        i := k
        continue
    i := i + 1
  return out

def parseOverlapRows (tree : System.FilePath) : IO (Std.HashMap String (Array String)) := do
  let p := tree / "docs/reports/overlaps.md"
  if !(← isRegularFile p) then return {}
  let .ok txt ← readUtf8File p | return {}
  let mut rows : Std.HashMap String (Array String) := {}
  let mut on := false
  for rawLine in (txt.replace "\r\n" "\n").splitOn "\n" do
    let line := trimStr rawLine
    if line.startsWith "## Current overlaps" || line.startsWith "## Current axiom overlaps" then
      on := true; continue
    if on && line.startsWith "## " && !line.startsWith "## Current" then break
    if on && line.contains '|' then
      let stripped := if line.startsWith "|" then String.ofList line.toList.tail! else line
      let cols := stripped.splitOn "|"
      if cols.length >= 2 then
        let col1 := cols[0]!
        for ref in extractOverlapRefs col1 do
          rows := rows.insert ref ((rows.getD ref #[]).push rawLine)
  return rows

inductive HeathSource where
  | none
  | lockMap (m : Std.HashMap String String)
  | iaXml (vol1Pages : Array String) (vol2Pages : Array String) (scans : Std.HashMap Nat String)
  | pngDir (dir : System.FilePath)
  deriving Inhabited

def parseDjVuPages (xmlBytes : ByteArray) : Array String := Id.run do
  let data := utf8Lossy xmlBytes
  let rawObjs := data.splitOn "<OBJECT"
  let mut out : Array String := #[]
  for obj in rawObjs.drop 1 do
    let mut lines : Array String := #[]
    let lineParts := obj.splitOn "<LINE>"
    for lp in lineParts.drop 1 do
      let lineContent := (lp.splitOn "</LINE>").headD ""
      let mut words : Array String := #[]
      for wp in (lineContent.splitOn "<WORD").drop 1 do
        match wp.splitOn ">" with
        | _ :: rest =>
          let inner := (">".intercalate rest).splitOn "</WORD>" |>.headD ""
          words := words.push (htmlUnescape inner)
        | [] => pure ()
      lines := lines.push (String.intercalate " " words.toList)
    out := out.push (collapseMultiSpaces (String.intercalate "\n" lines.toList))
  return out

def loadHeathSource (tree : System.FilePath) (heathOpt? : Option System.FilePath) :
    IO (Except String HeathSource) := do
  let lockCand? ← match heathOpt? with
    | some p =>
      if ← isRegularFile p then pure (some p)
      else if ← isRegularFile (p / "heath-1908.lock") then pure (some (p / "heath-1908.lock"))
      else pure none
    | none =>
      if ← isRegularFile (tree / "reads/heath-1908.lock") then pure (some (tree / "reads/heath-1908.lock"))
      else pure none
  if let some lockFile := lockCand? then
    let txt ← match ← readUtf8File lockFile with | .ok s => pure s | .error e => return .error e
    let mut m : Std.HashMap String String := {}
    for raw in txt.splitOn "\n" do
      let line := trimStr raw
      if line.isEmpty || line.startsWith "#" then continue
      match line.splitOn "  " with
      | [val, key] =>
        let k := trimStr key
        let v := trimStr val
        if !isHexLower64 v then return .error s!"{lockFile}: bad digest for {k}"
        m := m.insert k v
      | _ => return .error s!"{lockFile}: expected '<sha256>  <key>'"
    return .ok (.lockMap m)
  let some hDir := heathOpt? | return .ok .none
  if !(← isPathDir hDir) then return .error s!"not a directory: {hDir}"
  let xml1 := hDir / "ia/thirteenbookseu02heibgoog_djvu.xml"
  let pdf1 := hDir / "thirteenbookseu02heibgoog-pdf/thirteenbookseu02heibgoog.pdf"
  if (← isRegularFile xml1) && (← isRegularFile pdf1) then
    let xb1 ← IO.FS.readBinFile xml1
    let pb1 ← IO.FS.readBinFile pdf1
    let mut scans : Std.HashMap Nat String := {}
    scans := scans.insert 1 (Base.Sha256.digest (s!"{Base.Sha256.digest pb1}  pdf\n{Base.Sha256.digest xb1}  ocr\n").toUTF8)
    let p1 := parseDjVuPages xb1
    let xml2 := hDir / "ia/thirteenbookseu00heibgoog_djvu.xml"
    let pdf2 := hDir / "thirteenbookseu00heibgoog-pdf/thirteenbookseu00heibgoog.pdf"
    let mut p2 : Array String := #[]
    if (← isRegularFile xml2) && (← isRegularFile pdf2) then
      let xb2 ← IO.FS.readBinFile xml2
      let pb2 ← IO.FS.readBinFile pdf2
      scans := scans.insert 2 (Base.Sha256.digest (s!"{Base.Sha256.digest pb2}  pdf\n{Base.Sha256.digest xb2}  ocr\n").toUTF8)
      p2 := parseDjVuPages xb2
    return .ok (.iaXml p1 p2 scans)
  if ← isPathDir (hDir / "vol1") then
    return .ok (.pngDir hDir)
  return .error s!"{hDir}: expected IA DjVu XML+PDF, heath-1908.lock, or vol1/ PNG folder"

def resolveGateRubric (tree : System.FilePath) (gateOpt? : Option System.FilePath)
    (requireNonEmpty : Bool := false) : IO (Except String (Option String)) := do
  let p? ← match gateOpt? with
    | some p =>
      if !(← isRegularFile p) then return .error s!"missing gate file: {p}"
      pure (some p)
    | none =>
      if ← isRegularFile (tree / "reads/GATE.md") then pure (some (tree / "reads/GATE.md"))
      else pure none
  match p? with
  | none => return .ok none
  | some p =>
    match ← readUtf8File p with
    | .error e => return .error e
    | .ok txt =>
      let mark := "\n<!-- PROMPT BODY -->\n"
      match txt.splitOn mark with
      | _ :: after :: rest =>
        let body := String.intercalate mark (after :: rest)
        if requireNonEmpty && (trimStr body).isEmpty then
          return .error "gate rubric has an empty prompt body"
        return .ok (some (Base.Sha256.digest body.toUTF8))
      | _ => return .ok (some "absent")

def resolveOwnedFiles (tree : System.FilePath) (unitObj : Base.Value) : IO (Array String) := do
  let owns := (valField? unitObj "charter" >>= fun c => valField? c "owns" >>= valList?).getD #[] |>.filterMap valStr?
  let mut set : Std.HashSet String := {}
  for pat in owns do
    if pat.startsWith "!" then continue
    if !pat.contains '*' then
      set := set.insert pat
    else
      let (dir, basePat) := dirBaseSplit pat
      let dPath := if dir.isEmpty then tree else tree / dir
      if ← isPathDir dPath then
        for ent in ← dPath.readDir do
          let fname := ent.fileName
          if globMatch basePat fname then
            set := set.insert (if dir.isEmpty then fname else s!"{dir}/{fname}")
  return sortStrs set.toArray

-- bz begin
-- BookIUnit is shared with the scanner/ownership layer in V1.BookZero.
-- bz end

def loadBookIUnits (tree : System.FilePath) (requireAll48 : Bool := true) : IO (Except String (Array BookIUnit)) := do
  let p := tree / "units/units.json"
  let txt ← match ← readTreeUtf8 tree "units/units.json" with
    | .ok s => pure s
    | .error e => return .error e
  let doc ← match parseJsonStr txt with | .ok d => pure d | .error e => return .error s!"{p}: {e}"
  let some unitsArr := valField? doc "units" >>= valList? | return .error s!"{p}: missing units array"
  let mut out : Array BookIUnit := #[]
  let mut seenNums : Std.HashSet Nat := {}
  for u in unitsArr do
    let kind := (valFieldStr? u "kind").getD ""
    let short := (valFieldStr? u "short").getD ""
    if kind == "proposition" && short.startsWith "I." then
      if let some n := (String.ofList (short.toList.drop 2)).toNat? then
        if 1 <= n && n <= 48 then
          if seenNums.contains n then
            return .error s!"{p}: duplicate Book I proposition unit {short}"
          seenNums := seenNums.insert n
          out := out.push ⟨n, short, u⟩
  if out.isEmpty then return .error s!"{p}: no Book I proposition units found"
  let sorted := out.qsort (fun a b => a.num < b.num)
  if requireAll48 then
    for idx in [:sorted.size] do
      if sorted[idx]!.num != idx + 1 then
        return .error s!"{p}: non-contiguous Book I unit numbers at {sorted[idx]!.short}"
    if sorted.size != 48 then
      return .error s!"{p}: expected 48 Book I proposition units (I.1..I.48), found {sorted.size}"
  let bookIDir := tree / "Elements/BookI"
  if ← checkedTreeDir tree "Elements/BookI" then
    for ent in ← bookIDir.readDir do
      let fn := ent.fileName
      if fn.startsWith "Prop" && fn.endsWith ".lean" && fn.length == 11 then
        let mid := String.ofList ((fn.toList.drop 4).take 2)
        if mid.toList.all Char.isDigit then
          if let some n := mid.toNat? then
            if 1 <= n && n <= 48 && !seenNums.contains n then
              return .error s!"{p}: Elements/BookI/{fn} exists on disk but proposition unit I.{n} is missing or not kind='proposition'"
  return .ok sorted

def ownFactRefs (freshByRef : Std.HashMap String Base.Value) (u : BookIUnit) : Array String :=
  match freshByRef[u.short]? with
  | some me => #[u.short] ++ ((valField? me "attached" >>= valList?).getD #[] |>.filterMap valStr?)
  | none => #[u.short]

/-- The facts files behind the lemma stamp, shared with E10; the unit proof is already owned. `pathKey` shapes the
    anchor of a `lemmas_path:` key (E10 passes its `segSafe`); the read sets use only the message. -/
def oneHopLemmaPaths (byRef : Std.HashMap String Base.Value) (u : BookIUnit)
    (pathKey : String → String := id) : Except (String × String) (Array String) := do
  let nn := pad2 u.num
  let ownLean := s!"Elements/BookI/Prop{nn}.lean"
  let mut fileSet : Std.HashSet String := {}
  let collectFile := fun (fPath : String) (acc : Std.HashSet String) =>
    if (trimStr fPath).isEmpty then Except.ok acc
    else match canonTreeRelPath fPath with
      | .error err => Except.error (s!"lemmas_path:{pathKey fPath}", s!"invalid referenced lemma path '{fPath}': {err}")
      | .ok canon =>
        if canon == ownLean then Except.ok acc
        else Except.ok (acc.insert canon)
  for r in ownFactRefs byRef u do
    let some ent := byRef[r]? | continue
    if let some steps := valField? ent "shared_steps" >>= valList? then
      for st in steps do
        if let some fPath := valFieldStr? st "file" then
          match collectFile fPath fileSet with
          | .ok fs' => fileSet := fs'
          | .error finding => throw finding
    if let some inh := valField? ent "inherited" >>= valDict? then
      for (_, arrVal) in inh do
        if let some arr := valList? arrVal then
          for lem in arr do
            if let some fPath := valFieldStr? lem "file" then
              match collectFile fPath fileSet with
              | .ok fs' => fileSet := fs'
              | .error finding => throw finding
  return sortStrs fileSet.toArray

/-- Add only raw file bindings; existing owned-file keys keep their digest and form. -/
private def fileReadKeys (tree : System.FilePath) (files : Array String)
    (m : Std.HashMap String String) : IO (Std.HashMap String String) := do
  let mut out := m
  for rel in files do
    let key := "file:" ++ rel
    if out.contains key then continue
    let digest ← if ← isRegularFile (tree / rel) then
        pure (Base.Sha256.digest (← IO.FS.readBinFile (tree / rel)))
      else pure "absent"
    out := out.insert key digest
  return out

/-- The unit's facts lemma files, plus other Book I proof files reached by the declaration walk. -/
def lemmaReadKeys (tree : System.FilePath) (u : BookIUnit)
    (byRef : Std.HashMap String Base.Value) (m : Std.HashMap String String)
    (dependencyFiles : Array String := #[]) : IO (Except String (Std.HashMap String String)) := do
  let files ← match oneHopLemmaPaths byRef u with
    | .ok fs => pure fs
    | .error (_, msg) => return .error msg
  return .ok (← fileReadKeys tree (files ++ dependencyFiles) m)

def computeUnitManifest
    (tree : System.FilePath) (u : BookIUnit) (maxProp : Nat)
    (byRef : Std.HashMap String Base.Value) (byName : Std.HashMap String String)
    (gMap : Std.HashMap String GraphNode) (ovRows : Std.HashMap String (Array String))
-- bz begin
    (termsDoc : Option Base.Value) (heathSrc : HeathSource) (gateHash? : Option String)
    (normalization : Array Exclusion := semanticPageProjects) :
-- bz end
    IO (Except String (Std.HashMap String String × Std.HashSet String)) := do
  let some me := byRef[u.short]? | return .error s!"facts.json missing entry for {u.short}"
  let attached := (valField? me "attached" >>= valList?).getD #[] |>.filterMap valStr?
  let ownRefs := #[u.short] ++ attached
  let mut ownNames : Std.HashSet String := {}
  let mut m : Std.HashMap String String := {}
  let mut ownTexts : Array String := #[]
  let mut extKeys : Std.HashSet String := {}

  for r in ownRefs do
    let some e := byRef[r]? | m := m.insert ("facts:" ++ r) "absent"; continue
    let eName := (valFieldStr? e "name").getD s!"BookI.Prop{u.num}"
    ownNames := ownNames.insert ("Elements." ++ eName)
-- bz begin
    match factFormDigest u e with
-- bz end
    | .ok d => m := m.insert ("facts:" ++ r) d
    | .error err => return .error s!"{u.short}: facts:{r}: {err}"

  let owned ← resolveOwnedFiles tree u.json
  for rel in owned do
    if ← isRegularFile (tree / rel) then
      let raw ← IO.FS.readBinFile (tree / rel)
      if rel.startsWith "review/" then
        let some src := String.fromUTF8? raw | return .error s!"{rel}: invalid UTF-8"
-- bz begin
        match recordTextForm normalization u.short src with
-- bz end
        | .ok d => m := m.insert ("record:" ++ rel) d
        | .error err => return .error s!"{rel}: {err}"
      else
        m := m.insert ("file:" ++ rel) (Base.Sha256.digest raw)
      if !rel.endsWith ".svg" then
        ownTexts := ownTexts.push (utf8Lossy raw)
    else
      if rel.startsWith "review/" then m := m.insert ("record:" ++ rel) "absent"
      else m := m.insert ("file:" ++ rel) "absent"

  let pageRel := s!"book/I/{pad2 u.num}.md"
  if ← isRegularFile (tree / pageRel) then
    let raw ← IO.FS.readBinFile (tree / pageRel)
-- bz begin
    match pageFormDigest normalization (pageProjection u gMap) u.short raw with
-- bz end
    | .ok d => m := m.insert ("page:" ++ pageRel) d
    | .error err => return .error s!"{pageRel}: {err}"
  else
    m := m.insert ("page:" ++ pageRel) "absent"

  let mut extraSet : Std.HashSet String := {}
  for r in ownRefs do
    if let some e := byRef[r]? then
      for ax in (valField? e "axioms" >>= valList?).getD #[] |>.filterMap valStr? do
        extraSet := extraSet.insert ("Elements." ++ ax)
      for cn in (valField? e "common_notions" >>= valList?).getD #[] |>.filterMap valStr? do
        let k := (cn.splitOn " ").getLast!
        extraSet := extraSet.insert ("Elements.CommonNotion" ++ k)
        if k == "4" then
          extraSet := extraSet.insert "Elements.CommonNotion4.angle" |>.insert "Elements.CommonNotion4.triangle"
  let extraArr := sortStrs extraSet.toArray

  -- Walk dependency graph (SPEC 1.4)
  let mut comps : Array (String × String × String) := #[] -- (key, kind, declName)
  let mut compSeen : Std.HashSet String := {}
  let mut walkCited : Std.HashSet String := {}
  let mut seen : Std.HashSet String := {}
  let mut todo : Array String := ownNames.toArray ++ extraArr
  while !todo.isEmpty do
    let c := todo.back!
    todo := todo.pop
    if seen.contains c then continue
    seen := seen.insert c
    let some r := gMap[c]? | continue
    let some o := ownerOf c gMap | do
      todo := todo ++ r.typeUses ++ r.valueUses; continue
    let some orow := gMap[o]? | continue
    if ownNames.contains o || ownNames.contains c then
      todo := todo ++ r.typeUses ++ r.valueUses
    else if let some cref := byName[o]? then
      walkCited := walkCited.insert cref
      todo := todo ++ r.typeUses
    else if orow.kind == "axiom" then
      let k := "axiom:" ++ o
      if !compSeen.contains k then compSeen := compSeen.insert k; comps := comps.push (k, "axiom", o)
      todo := todo ++ r.typeUses
    else if orow.kind == "opaque" || (orow.kind == "theorem" && !isBookModule orow.module) then
      let k := "stmt:" ++ o
      if !compSeen.contains k then compSeen := compSeen.insert k; comps := comps.push (k, "stmt", o)
      todo := todo ++ r.typeUses
    else
      let k := "decl:" ++ o
      if !compSeen.contains k then compSeen := compSeen.insert k; comps := comps.push (k, "decl", o)
      todo := todo ++ r.typeUses ++ r.valueUses

  for e in extraArr do
    if !gMap.contains e then
      let k := "axiom:" ++ e
      if !compSeen.contains k then compSeen := compSeen.insert k; comps := comps.push (k, "axiom", e)

  let leanRel := s!"Elements/BookI/Prop{pad2 u.num}.lean"
  -- A nested helper can have a cited proposition as its lexical owner (e.g.
  -- Prop46.construction). Follow helper bodies for file coverage without changing
  -- the cited/decl forms or crossing another facts entry's proof boundary.
  let mut dependencyFiles : Array String := #[]
  let mut fileSeen : Std.HashSet String := {}
  let mut fileTodo := ownNames.toArray ++ extraArr
  while !fileTodo.isEmpty do
    let name := fileTodo.back!
    fileTodo := fileTodo.pop
    if fileSeen.contains name then continue
    fileSeen := fileSeen.insert name
    let some row := gMap[name]? | continue
    if !ownNames.contains name && byName.contains name then
      fileTodo := fileTodo ++ row.typeUses
      continue
    let rel := moduleFile row.module
    let propPrefix := "Elements/BookI/Prop"
    let nn := String.ofList ((rel.toList.drop propPrefix.length).take 2)
    if row.kind != "axiom" && row.kind != "opaque" && rel != leanRel &&
        rel == propPrefix ++ nn ++ ".lean" && nn.length == 2 && nn.toList.all Char.isDigit then
      dependencyFiles := dependencyFiles.push rel
    fileTodo := fileTodo ++ row.typeUses ++ row.valueUses
  m ← match ← lemmaReadKeys tree u byRef m dependencyFiles with
    | .ok updated => pure updated
    | .error e => return .error s!"{u.short}: {e}"
  for (key, kind, declName) in comps do
    let some row := gMap[declName]? | m := m.insert key "absent"; continue
    if moduleFile row.module == leanRel then continue
    let some (ra, rb) := row.range? | m := m.insert key "absent"; continue
    let some text ← spanText? tree row.module ra rb | m := m.insert key "absent"; continue
-- bz begin
    if row.typeStr.isEmpty then return .error s!"{declName}: missing elaborated type"
    if kind == "decl" then
      if (row.kind == "def" || row.kind == "inductive" ||
          (row.kind == "theorem" && isBookModule row.module)) && row.value == .null then
        return .error s!"{declName}: missing elaborated value"
      let form := if notOwnedBy u (moduleFile row.module) then textForm text else docForm text
      match form with
      | .ok stripped =>
        match cjDigest (.dict #[(Base.str "kind", Base.vs row.kind), (Base.str "text", Base.vs stripped),
            (Base.str "type", Base.vs row.typeStr), (Base.str "value", row.value)]) with
        | .ok d => m := m.insert key d
        | .error err => return .error s!"{declName}: {err}"
      | .error err => return .error s!"{declName}: {err}"
    else if notOwnedBy u (moduleFile row.module) then
      match cjDigest (.dict #[(Base.str "kind", Base.vs row.kind), (Base.str "type", Base.vs row.typeStr)]) with
      | .ok d => m := m.insert key d
      | .error err => return .error s!"{declName}: {err}"
    else
-- bz end
      match extractDocstrings text with
      | .ok docs =>
        let obj := Base.Value.dict #[
          (Base.str "kind", Base.vs row.kind),
          (Base.str "type", Base.vs row.typeStr),
          (Base.str "doc", .list (docs.map Base.vs))
        ]
        match cjDigest obj with
        | .ok d => m := m.insert key d
        | .error err => return .error s!"{declName}: {err}"
      | .error err => return .error s!"{declName}: {err}"

  let mut citedSet := walkCited
  for r in ownRefs do
    if let some e := byRef[r]? then
      for c in (valField? e "cites" >>= valList?).getD #[] |>.filterMap valStr? do
        citedSet := citedSet.insert c
  let ownRefSet : Std.HashSet String := ownRefs.foldl (·.insert ·) {}
  for c in sortStrs citedSet.toArray do
    if ownRefSet.contains c then continue
    match byRef[c]? with
    | some ce =>
      -- bz begin
      match citedFormDigest ce with
      -- bz end
      | .ok d => m := m.insert ("cited:" ++ c) d
      | .error err => return .error s!"cited:{c}: {err}"
    | none => m := m.insert ("cited:" ++ c) "absent"

  let pages ← heathPagesFor tree u.num maxProp ownTexts
  let mut scanVols : Std.HashSet Nat := {}
  if !pages.isEmpty then scanVols := scanVols.insert 1
  for (v, p) in pages do
    scanVols := scanVols.insert v
    let hk := s!"heath:v{v}-p{pad3 p}"
    match heathSrc with
    | .lockMap lm => m := m.insert hk (lm.getD hk "absent")
    | .iaXml p1 p2 _ =>
      let leaf := p + (if v == 1 then 20 else 12)
      let arr := if v == 1 then p1 else p2
      if h : leaf < arr.size then m := m.insert hk (Base.Sha256.digest arr[leaf].toUTF8)
      else m := m.insert hk "absent"
    | .pngDir dir =>
      if !(← isRegularFile (dir / s!"vol{v}/p{pad3 p}.png")) then
        m := m.insert hk "absent"
      else
        m := m.insert hk "<external>"
        extKeys := extKeys.insert hk
    | .none =>
      m := m.insert hk "<external>"
      extKeys := extKeys.insert hk
  for v in (scanVols.toArray.qsort (· < ·)) do
    let sk := s!"scan:v{v}"
    match heathSrc with
    | .lockMap lm => m := m.insert sk (lm.getD sk "absent")
    | .iaXml _ _ scans => m := m.insert sk (scans.getD v "absent")
    | .pngDir _ | .none =>
      m := m.insert sk "<external>"
      extKeys := extKeys.insert sk

  let mut ovKeys : Std.HashSet String := {}
  ovKeys := ovKeys.insert u.short
  for c in citedSet do
    let base := (c.splitOn " ").headD c
    ovKeys := ovKeys.insert base
  for r in sortStrs ovKeys.toArray do
    if let some rs := ovRows[r]? then
      m := m.insert ("overlap:" ++ r) (Base.Sha256.digest (String.intercalate "\n" rs.toList).toUTF8)

  let recPath := tree / s!"review/I/{pad2 u.num}.toml"
  if ← isRegularFile recPath then
    match ← readUtf8File recPath with
    | .ok recTxt =>
      if let .ok recVal := parseTomlStr recTxt then
        let tags := (valField? recVal "representation" >>= fun rp => valField? rp "tags" >>= valList?).getD #[] |>.filterMap valStr?
        for t in tags do
          let mut foundEnt : Option Base.Value := none
          if let some td := termsDoc then
            if let some d@(Base.Value.dict _) := valField? td t then
              foundEnt := some d
            else if let some pairs := valDict? td then
              for (_, v) in pairs do
                if foundEnt.isNone then
                  if let some d@(Base.Value.dict _) := valField? v t then
                    foundEnt := some d
          match foundEnt with
          | some ent =>
            match cjDigest ent with
            | .ok d => m := m.insert ("term:" ++ t) d
            | .error err => return .error s!"term:{t}: {err}"
          | none => m := m.insert ("term:" ++ t) "absent"
    | .error e => return .error e

  match gateHash? with
  | some h => m := m.insert "rubric:gate" h
  | none =>
    m := m.insert "rubric:gate" "<external>"
    extKeys := extKeys.insert "rubric:gate"

  return .ok (m, extKeys)

structure UnitTsvRow where
  unit : String
  digest : String
  claude : String
  astra : String
  deriving Inhabited

structure Settlement where
  unit : String
  family : String
  readSpec : String
  readSha : String
  item : String
  ground : String
  matchPattern : String
  matchRx : Base.Regex.Pattern
  ruling : String
  words : String
  bound : Array (String × String)
  deriving Inhabited

def parseUnitsTsv (p : System.FilePath) : IO (Except String (Std.HashMap String UnitTsvRow)) := do
  if !(← isRegularFile p) then return .error s!"missing {p}"
  let txt ← match ← readUtf8File p with | .ok s => pure s | .error e => return .error e
  let lines := splitNonEmptyLines txt
  if lines.isEmpty then return .error s!"{p}: empty TSV"
  if lines[0]! != "unit\tread_set_digest\tclaude\tastra" then
    return .error s!"{p}: unexpected header '{lines[0]!}'"
  let mut m : Std.HashMap String UnitTsvRow := {}
  for i in [1 : lines.size] do
    let cols := lines[i]!.splitOn "\t"
    match cols with
    | [u, d, c, a] =>
      if !isHexLower64 d then return .error s!"{p}:{i + 1}: invalid read_set_digest for {u}"
      if m.contains u then return .error s!"{p}:{i + 1}: duplicate unit {u}"
      m := m.insert u ⟨u, d, c, a⟩
    | _ => return .error s!"{p}:{i + 1}: expected 4 tab-separated columns"
  return .ok m

private def parseReadSpec (raw : String) : Except String String := do
  let cs := raw.toList.toArray
  let mut atIdx? : Option Nat := none
  for i in [:cs.size] do
    if cs[i]! == '@' then atIdx? := some i
  let some idx := atIdx?
    | throw s!"read column missing '@<sha256>': {raw}"
  let folder := trimStr (String.ofList (cs.extract 0 idx).toList)
  let sha := trimStr (String.ofList (cs.extract (idx + 1) cs.size).toList)
  if folder.isEmpty then
    throw s!"read column missing folder before '@': {raw}"
  if !isHexLower64 sha then
    throw s!"read column has invalid answer sha256: {sha}"
  return sha

private def parseBoundSpec (raw : String) : Except String (Array (String × String)) := do
  let t := trimStr raw
  if t == "-" then return #[]
  if t.isEmpty then throw "empty bound column (expected '-' or path=sha256 pairs)"
  let mut out : Array (String × String) := #[]
  for entryRaw in t.splitOn ";" do
    let entry := trimStr entryRaw
    if entry.isEmpty then
      throw s!"empty entry in bound column: {raw}"
    match entry.splitOn "=" with
    | [relRaw, shaRaw] =>
      let rel := trimStr relRaw
      let sha := trimStr shaRaw
      if rel.isEmpty || rel.startsWith "/" || rel.contains '\\' || (rel.splitOn "/").contains ".." then
        throw s!"invalid bound path '{rel}'"
      if !isHexLower64 sha then
        throw s!"invalid sha256 for bound path '{rel}': {sha}"
      out := out.push (rel, sha)
    | _ => throw s!"expected path=sha256 in bound column: {entry}"
  return out

def parseSettledTsv (p : System.FilePath) : IO (Except String (Array Settlement)) := do
  if !(← isRegularFile p) then return .ok #[]
  let txt ← match ← readUtf8File p with | .ok s => pure s | .error e => return .error e
  let mut out : Array Settlement := #[]
  let mut lineNo := 0
  let mut sawHeader := false
  for raw in (txt.replace "\r\n" "\n").splitOn "\n" do
    lineNo := lineNo + 1
    let t := trimStr raw
    if t.isEmpty || t.startsWith "#" then continue
    let cols := t.splitOn "\t"
    if !sawHeader then
      sawHeader := true
      if cols.headD "" == "unit" then continue
    if cols.length != 9 then
      return .error s!"{p}:{lineNo}: expected 9 tab-separated columns, got {cols.length}"
    let unit := trimStr cols[0]!
    let family := trimStr cols[1]!
    let readSpec := trimStr cols[2]!
    let item := trimStr cols[3]!
    let ground := trimStr cols[4]!
    let matchPattern := cols[5]!
    let ruling := trimStr cols[6]!
    let words := trimStr cols[7]!
    let boundRaw := cols[8]!
    if !["claude", "astra", "both"].contains family then
      return .error s!"{p}:{lineNo}: invalid family '{family}'"
    let readSha ← match parseReadSpec readSpec with
      | .ok s => pure s
      | .error e => return .error s!"{p}:{lineNo}: {e}"
    if trimStr matchPattern |>.isEmpty then
      return .error s!"{p}:{lineNo}: empty match regex"
    let matchRx ← match Base.Regex.compile (Base.str matchPattern) with
      | .ok pat => pure pat
      | .error e => return .error s!"{p}:{lineNo}: invalid match regex ({e.text})"
    let bound ← match parseBoundSpec boundRaw with
      | .ok bs => pure bs
      | .error e => return .error s!"{p}:{lineNo}: {e}"
    out := out.push {
      unit, family, readSpec, readSha, item, ground,
      matchPattern, matchRx, ruling, words, bound
    }
  return .ok out

def parseReadSetFile (p : System.FilePath) (expectedSha : String) :
    IO (Std.HashMap String String × String) := do
  if !(← isRegularFile p) then return ({}, "missing read-set file")
  let bytes ← IO.FS.readBinFile p
  let actualSha := Base.Sha256.digest bytes
  let mut shaNote := ""
  if actualSha != expectedSha then
    shaNote := s!"R(u) sha256 mismatch (file={String.ofList (actualSha.toList.take 12)} != UNITS.tsv={String.ofList (expectedSha.toList.take 12)})"
  let some txt := String.fromUTF8? bytes | return ({}, "read-set file is not valid UTF-8")
  let mut rs : Std.HashMap String String := {}
  let mut prevKey? : Option ByteArray := none
  let mut lineNo := 0
  for raw in txt.splitOn "\n" do
    lineNo := lineNo + 1
    if raw.isEmpty then continue
    match raw.splitOn "  " with
    | [val, key] =>
      if val != "absent" && !isHexLower64 val then
        return ({}, s!"bad digest at line {lineNo} for {key}")
      if rs.contains key then
        return ({}, s!"duplicate key {key} in read set")
      let kb := key.toUTF8
      if let some pk := prevKey? then
        if !bytesLT pk kb then
          return ({}, s!"read set not sorted by UTF-8 key at {key}")
      prevKey? := some kb
      rs := rs.insert key val
    | _ => return ({}, s!"malformed line {lineNo} in read set")
  return (rs, shaNote)

private def readAnswerSha? (readsDir : System.FilePath) (fam u : String) : IO (Option String) := do
  let p := readsDir / s!"gates/{fam}/{u}.answer.sha256"
  if !(← isRegularFile p) then return none
  match ← readUtf8File p with
  | .error _ => return none
  | .ok txt =>
    let t := trimStr txt
    if isHexLower64 t then return some t else return none

def checkBoundFiles (tree : System.FilePath) (bound : Array (String × String)) :
    IO (Option String) := do
  for (rel, expectedSha) in bound do
    let p := tree / rel
    if !(← isRegularFile p) then return some rel
    try
      let bytes ← IO.FS.readBinFile p
      if Base.Sha256.digest bytes != expectedSha then return some rel
    catch _ => return some rel
  return none

private def findingItemProse? (v : Base.Value) : Option String :=
  match v with
  | .str bs =>
    let t := trimStr (Base.text bs)
    if t.isEmpty then none else some t
  | .dict ps =>
    let parts := ps.filterMap fun (_, fv) =>
      match fv with
      | .str bs =>
        let t := trimStr (Base.text bs)
        if t.isEmpty then none else some t
      | _ => none
    if parts.isEmpty then none else some (String.intercalate " " parts.toList)
  | _ => none

def findingProseForVeto (doc : Base.Value) (v : String) : Array String := Id.run do
  let mut out : Array String := #[]
  if let some vetObj := valField? doc "vetoes" >>= valDict? then
    for (vk, vv) in vetObj do
      if vk == v then
        if let some flist := valField? vv "findings" >>= valList? then
          for f in flist do
            if let some txt := findingItemProse? f then
              out := out.push txt
  if let some flist := valField? doc "findings" >>= fun f => valField? f "veto" >>= valList? then
    for f in flist do
      match f with
      | .dict _ =>
        let matchesVeto := match valFieldStr? f "veto" with
          | some fv => fv == v
          | none => true
        if matchesVeto then
          if let some txt := findingItemProse? f then
            out := out.push txt
      | _ => pure ()
  return out

def checkSettlementMatch (tree : System.FilePath) (answerSha? : Option String)
    (texts : Array String) (cands : Array Settlement) : IO (Except String Settlement) := do
  if cands.isEmpty then
    return .error ""
  let mut reasons : Array String := #[]
  let mut matched? : Option Settlement := none
  for s in cands do
    let readOk := answerSha? == some s.readSha
    let matchOk := !texts.isEmpty && texts.all fun t => (Base.Regex.search s.matchRx (Base.str t)).isSome
    let boundFail? ← checkBoundFiles tree s.bound
    let boundOk := boundFail?.isNone
    if readOk && matchOk && boundOk then
      matched? := some s
    else
      if !readOk then
        let r := if answerSha?.isNone then "missing answer.sha256" else "read_sha mismatch"
        if !reasons.contains r then reasons := reasons.push r
      if !matchOk then
        let r := if texts.isEmpty then "missing veto evidence" else "match regex mismatch"
        if !reasons.contains r then reasons := reasons.push r
      if let some bp := boundFail? then
        let r := s!"bound file mismatch ({bp})"
        if !reasons.contains r then reasons := reasons.push r
  match matched? with
  | some s => return .ok s
  | none => return .error (String.intercalate ", " reasons.toList)

def checkFamilyGate (tree readsDir : System.FilePath) (u fam tsvVerdict : String)
    (settled : Array Settlement) : IO (Bool × Array String × Array String) := do
  let gPath := readsDir / s!"gates/{fam}/{u}.json"
  if !(← isRegularFile gPath) then
    let extra := if tsvVerdict != "missing" then s!" (UNITS.tsv={tsvVerdict})" else ""
    return (false, #[s!"{fam}: missing gate block{extra}"], #[])
  let txt ← match ← readUtf8File gPath with
    | .ok s => pure s
    | .error e => return (false, #[s!"{fam}: {e}"], #[])
  let doc ← match parseJsonStr txt with
    | .ok v => pure v
    | .error e => return (false, #[s!"{fam}: {e}"], #[])
  let answerSha? ← readAnswerSha? readsDir fam u
  let mut probs : Array String := #[]
  if valFieldStr? doc "unit" != some u then
    probs := probs.push s!"{fam}: unit mismatch in gate block"
  if (valField? doc "complete") != some (.bool true) then
    probs := probs.push s!"{fam}: incomplete (complete != true)"
  let verdict := (valFieldStr? doc "verdict").getD "<missing>"
  if verdict != tsvVerdict then
    probs := probs.push s!"{fam}: verdict '{verdict}' != UNITS.tsv '{tsvVerdict}'"
  let mut firedVetoes : Array (String × String) := #[]
  if let some vetObj := valField? doc "vetoes" >>= valDict? then
    for (vk, vv) in vetObj do
      if (valField? vv "fires") == some (.bool true) then
        let ev := (valFieldStr? vv "evidence").getD ""
        firedVetoes := firedVetoes.push (vk, ev)
  let mut blockingSupply : Array (String × String × String × String) := #[]
  if let some supArr := valField? doc "supply" >>= valList? then
    for s in supArr do
      let sid := (valFieldStr? s "id").getD "?"
      let need := (valFieldStr? s "need").getD ""
      let for_ := (valFieldStr? s "for").getD ""
      if let some (.str bStr) := valField? s "blocks" then
        let blk := Base.text bStr
        if !blk.isEmpty then blockingSupply := blockingSupply.push (sid, need, for_, blk)
  let mut settledDesc : Array String := #[]
  if verdict == "CLEAR" then
    if !firedVetoes.isEmpty || !blockingSupply.isEmpty then
      probs := probs.push s!"{fam}: CLEAR gate still has active veto/supply"
  else if verdict == "NOT CLEAR" then
    if firedVetoes.isEmpty && blockingSupply.isEmpty then
      probs := probs.push s!"{fam}: NOT CLEAR with no fired veto or blocking supply"
    for (v, ev) in firedVetoes do
      let cands := settled.filter fun s =>
        s.unit == u && (s.family == fam || s.family == "both") && s.item == s!"veto {v}"
      let mut texts : Array String := if (trimStr ev).isEmpty then #[] else #[ev]
      texts := texts ++ findingProseForVeto doc v
      match ← checkSettlementMatch tree answerSha? texts cands with
      | .ok hit => settledDesc := settledDesc.push s!"{fam}:veto {v} [{hit.ruling}] {hit.ground}"
      | .error "" => probs := probs.push s!"{fam}: unsettled veto {v}"
      | .error reason => probs := probs.push s!"{fam}: unsettled veto {v} (settlement rejected: {reason})"
    for (sid, need, for_, blk) in blockingSupply do
      let cands := settled.filter fun s =>
        s.unit == u && (s.family == fam || s.family == "both") && (s.item == "supply" || s.item == sid)
      let supText := s!"{sid} {need} {for_} {blk}"
      match ← checkSettlementMatch tree answerSha? #[supText] cands with
      | .ok hit => settledDesc := settledDesc.push s!"{fam}:supply {sid} [{hit.ruling}] {hit.ground}"
      | .error "" => probs := probs.push s!"{fam}: unsettled supply {sid} (blocks {blk})"
      | .error reason => probs := probs.push s!"{fam}: unsettled supply {sid} (blocks {blk}) (settlement rejected: {reason})"
  else
    probs := probs.push s!"{fam}: unexpected verdict '{verdict}'"
  return (probs.isEmpty, probs, settledDesc)

def readsTree (tree readsDir : System.FilePath)
    (heathOpt? : Option System.FilePath := none)
    (gateOpt? : Option System.FilePath := none)
    (workDir? : Option System.FilePath := none)
    -- bz begin
    (quiet : Bool := false)
    (normalization : Array Exclusion := semanticPageProjects) : IO (Outcome × String) := do
    -- bz end
  if !(← isPathDir tree) then return (.badInput, s!"not a directory: {tree}")
  if !(← isPathDir readsDir) then return (.badInput, s!"not a directory: {readsDir}")
  let hasLake := (← isRegularFile (tree / "lakefile.toml")) || (← isRegularFile (tree / "lakefile.lean"))
  if !hasLake || !(← isRegularFile (tree / "Certificate/Facts.lean")) then
    return (.badInput, s!"missing lakefile or Certificate/Facts.lean in {tree}")

  let units ← match ← loadBookIUnits tree false with | .ok us => pure us | .error e => return (.badInput, e)
  let tsvMap ← match ← parseUnitsTsv (readsDir / "UNITS.tsv") with | .ok m => pure m | .error e => return (.badInput, e)
  if tsvMap.size != units.size then
    return (.badInput, s!"UNITS.tsv has {tsvMap.size} rows, expected {units.size} Book I units")
  for u in units do
    if !tsvMap.contains u.short then return (.badInput, s!"UNITS.tsv missing row for {u.short}")

  let settled ← match ← parseSettledTsv (readsDir / "settled/OWNER-SETTLED.tsv") with
    | .ok xs => pure xs
    | .error e => return (.badInput, e)
  let heathSrc ← match ← loadHeathSource tree heathOpt? with | .ok s => pure s | .error e => return (.badInput, e)
  let gateHash? ← match ← resolveGateRubric tree gateOpt? with | .ok h => pure h | .error e => return (.badInput, e)

  let work ← match workDir? with | some d => pure d | none => defaultWorkDir tree
  if ← workOverlapsTree tree work then
    return (.badInput, s!"work directory overlaps source tree: {work}")
  let (factsJson, graphJson) ← match ← loadFactsAndGraph tree work with
    | .ok p => pure p
    | .error e =>
      if e.startsWith "timeout:build:" then return (.timeout "build", s!"unchecked: timeout ({e})")
      if e.startsWith "timeout:facts:" then return (.timeout "facts", s!"unchecked: timeout ({e})")
      if e.startsWith "timeout:env_audit:" then return (.timeout "env_audit", s!"unchecked: timeout ({e})")
      return (.fail, e)
  let gMap ← match parseGraphMap graphJson with | .ok g => pure g | .error e => return (.badInput, e)
  let some propArr := valField? factsJson "propositions" >>= valList?
    | return (.badInput, "facts.json missing propositions array")
  let mut byRef : Std.HashMap String Base.Value := {}
  let mut byName : Std.HashMap String String := {}
  for entry in propArr do
    if let some ref := valFieldStr? entry "ref" then
      byRef := byRef.insert ref entry
      if let some nm := valFieldStr? entry "name" then
        byName := byName.insert ("Elements." ++ nm) ref

  let ovRows ← parseOverlapRows tree
  let termsDoc ← if ← isRegularFile (tree / "review/terms.toml") then
      match ← readUtf8File (tree / "review/terms.toml") with
      | .ok s => pure (parseTomlStr s).toOption
      | .error _ => return (.badInput, "cannot read review/terms.toml")
    else pure none

  let maxProp := units.size
  let mut extSeen : Std.HashMap String String := {}
  let mut extUnchecked : Std.HashSet String := {}
  let mut clearCount := 0
  let mut voidUnits : Array String := #[]
  let mut openUnits : Array String := #[]
  let mut settledTotal := 0
  let mut voidDetailParts : Array String := #[]

  for u in units do
    let trow := tsvMap[u.short]!
    -- bz begin
    let (computed, unitExt) ← match ← computeUnitManifest tree u maxProp byRef byName gMap ovRows termsDoc heathSrc gateHash? normalization with
    -- bz end
      | .ok p => pure p
      | .error e => return (.badInput, e)
    for ek in unitExt do extUnchecked := extUnchecked.insert ek
    let rsPath := readsDir / s!"read-sets/{u.short}.txt"
    let (rs, rsErr) ← parseReadSetFile rsPath trow.digest
    let mut changedKeys : Array String := #[]
    if !rsErr.isEmpty then
      changedKeys := #[s!"read-set({rsErr})"]
    else
      let mut allKeysSet : Std.HashSet String := {}
      for (k, _) in computed do allKeysSet := allKeysSet.insert k
      for (k, _) in rs do allKeysSet := allKeysSet.insert k
      for k in sortStrs allKeysSet.toArray do
        match computed[k]?, rs[k]? with
        | some "<external>", some rv =>
          if let some prev := extSeen[k]? then
            if prev != rv then changedKeys := changedKeys.push s!"{k}(inconsistent)"
          else
            extSeen := extSeen.insert k rv
        | some cv, some rv =>
          if cv != rv then changedKeys := changedKeys.push k
        | _, _ => changedKeys := changedKeys.push k

    let (cOk, cProbs, cSettled) ← checkFamilyGate tree readsDir u.short "claude" trow.claude settled
    let (aOk, aProbs, aSettled) ← checkFamilyGate tree readsDir u.short "astra" trow.astra settled
    let openProbs := cProbs ++ aProbs
    let allSettled := cSettled ++ aSettled
    if changedKeys.isEmpty && cOk && aOk then
      settledTotal := settledTotal + allSettled.size
      clearCount := clearCount + 1
      if !quiet then
        let sNote := if allSettled.isEmpty then "" else "\tsettled: " ++ String.intercalate "; " allSettled.toList
        IO.println s!"{u.short}\tCLEAR{sNote}"
    else
      let isVoid := !changedKeys.isEmpty
      let isOpen := !openProbs.isEmpty
      if isVoid then
        voidUnits := voidUnits.push u.short
        voidDetailParts := voidDetailParts.push (u.short ++ ":" ++ String.intercalate "," changedKeys.toList)
      if isOpen then
        openUnits := openUnits.push u.short
      if !quiet then
        if isVoid && isOpen then
          IO.println s!"{u.short}\tVOID\t{String.intercalate ", " changedKeys.toList}; OPEN: {String.intercalate "; " openProbs.toList}"
        else if isVoid then
          IO.println s!"{u.short}\tVOID\t{String.intercalate ", " changedKeys.toList}"
        else
          IO.println s!"{u.short}\tOPEN\t{String.intercalate "; " openProbs.toList}"

  let treeHash ← match ← treeSha256 tree with
    | .ok h => pure (String.ofList (h.toList.take 12))
    | .error e => return (.badInput, e)
  let mut detail := s!"tree={treeHash}; units={units.size}; clear={clearCount}/{units.size}; void_units={voidUnits.size}; open_units={openUnits.size}; settled={settledTotal}; unchecked_ext={extUnchecked.size}"
  if !voidUnits.isEmpty then
    detail := detail ++ "; void=[" ++ String.intercalate "," voidUnits.toList ++ "] void_keys=[" ++ String.intercalate "; " voidDetailParts.toList ++ "]"
  if !openUnits.isEmpty then
    detail := detail ++ "; open=[" ++ String.intercalate "," openUnits.toList ++ "]"
  -- GAPS.md items 1-2 (R662.3): a key this run could not compute (`<external>`: no Heath store, no gate rubric) is
  -- never allowed to pass, as E19/E20 refuse it (`external_unchecked`) and `--emit` refuses it.
  let extSource := (extUnchecked.toArray.filter fun k => k.startsWith "heath:" || k.startsWith "scan:").size
  if extSource > 0 then
    detail := detail ++ s!"; external_unchecked: {extSource} heath/scan keys (give --heath DIR: the IA scans or heath-1908.lock)"
  if extUnchecked.contains "rubric:gate" then
    detail := detail ++ "; external_unchecked: rubric:gate (give --gate FILE)"
  if clearCount == units.size && extUnchecked.isEmpty then
    return (.pass, detail)
  else
    return (.fail, detail)

-- bz begin
def runReads (args : List String) (normalization : Array Exclusion := semanticPageProjects) : IO UInt32 := do
-- bz end
  let mut pos : Array System.FilePath := #[]
  let mut heath? : Option System.FilePath := none
  let mut gate? : Option System.FilePath := none
  let mut work? : Option System.FilePath := none
  let mut quiet := false
  let mut rest := args
  while !rest.isEmpty do
    match rest with
    | "--heath" :: d :: xs => heath? := some d; rest := xs
    | "--gate" :: f :: xs => gate? := some f; rest := xs
    | "--work" :: d :: xs => work? := some d; rest := xs
    | "--quiet" :: xs => quiet := true; rest := xs
    | a :: xs =>
      if a.startsWith "-" then
        return ← printSummary "reads" .badInput s!"unknown option: {a}"
      pos := pos.push a
      rest := xs
    | [] => break
  if pos.size != 2 then
    return ← printSummary "reads" .badInput "usage: v1 reads TREE READS [--heath DIR] [--gate FILE] [--work DIR] [--quiet]"
  -- bz begin
  let (o, detail) ← readsTree pos[0]! pos[1]! heath? gate? work? quiet normalization
  -- bz end
  printSummary "reads" o detail


/-- W01: dump the dependency graph from the engine's already built, outside work copy.
    The control owns scratch and removes it; no source or build output is written to the judged tree. -/
def dumpReadGraph (work scratch : System.FilePath) (timeoutMs? : Option Nat := none)
    (stepTimeouts : StepTimeouts := {}) : IO (Except String Base.Value) := do
  -- bz begin
  let scratch ← IO.FS.realPath scratch
  -- bz end
  let out := scratch / "graph.json"
  let src := scratch / "ReadGraph.lean"
  IO.FS.writeFile src (mkGraphDumpSource out)
  let lake ← resolveTool "lake"
  let env := (← toolEnv) ++ #[("LEAN_PATH", none), ("LEAN_SRC_PATH", none)]
  let limit ← resolveStepTimeoutMs "env_audit" timeoutMs? stepTimeouts
  let res ← runProcTimed lake #["env", "lean", src.toString] (some work) env (some limit)
  if res.timedOut then return .error "timeout:env_audit"
  if res.exitCode != 0 then return .error "dependency graph dump failed"
  if !(← isRegularFile out) then return .error "dependency graph dump produced no output"
  let txt ← match ← readUtf8File out with | .ok s => pure s | .error e => return .error e
  let doc ← match parseJsonStr txt with | .ok v => pure v | .error e => return .error e
  if !(valList? doc).any (!·.isEmpty) then return .error "empty dependency graph"
  return .ok doc
-- bz begin
/-- The public read binding. All consumers use the same manifest computation. -/
def unitManifest
    (tree : System.FilePath) (u : BookIUnit) (maxProp : Nat)
    (byRef : Std.HashMap String Base.Value) (byName : Std.HashMap String String)
    (gMap : Std.HashMap String GraphNode) (ovRows : Std.HashMap String (Array String))
    (termsDoc : Option Base.Value) (heathSrc : HeathSource) (gateHash? : Option String)
    (normalization : Array Exclusion := semanticPageProjects) :
    IO (Except String (Std.HashMap String String)) := do
  return (← computeUnitManifest tree u maxProp byRef byName gMap ovRows termsDoc heathSrc gateHash? normalization).map (·.1)

/-- The exact view of unowned Lean handed to a unit reader. -/
def leanUsedText (tree : System.FilePath) (u : BookIUnit) (m : Std.HashMap String String)
    (g : Std.HashMap String GraphNode) : IO (Except String String) := do
  let mut out := ""
  for (key, _) in m.toArray.qsort (fun a b => bytesLT a.1.toUTF8 b.1.toUTF8) do
    let [kind, name] := key.splitOn ":" | continue
    if !#["axiom", "stmt", "decl"].contains kind then continue
    let some row := g[name]? | return .error s!"{key}: declaration missing from graph"
    if !notOwnedBy u (moduleFile row.module) then continue
    let some (a, b) := row.range? | return .error s!"{key}: declaration has no range"
    let some src ← spanText? tree row.module a b | return .error s!"{key}: missing declaration source"
    let text ← match textForm src with | .error e => return .error e | .ok t => pure t
    out := out ++ s!"{key}\t{row.kind}\t{row.typeStr}\t{Base.Sha256.digest text.toUTF8}\n"
  return .ok out

/-- Shared Lean means no proposition reader owns its prose. Later books are outside this build. -/
def sharedLeanFiles (tree : System.FilePath) (units : Array BookIUnit) : IO (Array String) := do
  let owned := units.foldl (fun acc u => acc ++ ownedLean u) #[]
  -- Cache-like directory names beneath Elements are source data too.
  let files ← elementsLeanFiles tree
  return files.filter fun p => p.endsWith ".lean" && p.startsWith "Elements/" &&
    !p.startsWith "Elements/BookII/" && !p.startsWith "Elements/BookIII/" && !owned.contains p

/-- Audit binding, shared by emit and BZ1; unit folders never substitute a second audit set. -/
def sharedLeanReadSet (tree : System.FilePath) (units : Array BookIUnit)
    (heath : HeathSource) (rubric? : Option String) : IO (Except String (Std.HashMap String String)) := do
  let files ← sharedLeanFiles tree units
  if files.isEmpty then return .error "shared Lean audit has no files"
  let mut m : Std.HashMap String String := {}
  let mut pages : Std.HashSet (Nat × Nat) := {}
  for p in [153:156] do pages := pages.insert (1, p)
  for path in files ++ #["AXIOMS.md", "Certificate/axioms.lock"] do
    if !(← isRegularFile (tree / path)) then
      m := m.insert ("file:" ++ path) "absent"
      continue
    let bytes ← IO.FS.readBinFile (tree / path)
    m := m.insert ("file:" ++ path) (Base.Sha256.digest bytes)
    if path.endsWith ".lean" then
      let some src := String.fromUTF8? bytes | return .error s!"{path}: invalid UTF-8"
      let sc ← match Fidelity.scan src with | .ok s => pure s | .error e => return .error s!"{path}: {e}"
      let a := Fidelity.chars src
      for (i, j) in sc.comments do
        for vp in citedPagesIn (Fidelity.slice a i j) do pages := pages.insert vp
  for (v, p) in pages.toArray do
    let key := s!"heath:v{v}-p{pad3 p}"
    let sha := match heath with
      | .lockMap lm => lm.getD key "absent"
      | .iaXml p1 p2 _ =>
        let arr := if v == 1 then p1 else p2
        let leaf := p + (if v == 1 then 20 else 12)
        if h : leaf < arr.size then Base.Sha256.digest arr[leaf].toUTF8 else "absent"
      | _ => "<external>"
    m := m.insert key sha
  m := m.insert "rubric:bookzero" (rubric?.getD "<external>")
  return .ok m

def renderReadSet (m : Std.HashMap String String) : String :=
  String.join (((m.toArray.qsort (fun a b => bytesLT a.1.toUTF8 b.1.toUTF8)).toList).map fun (k, v) => s!"{v}  {k}\n")

def heathPairDigest (png text : ByteArray) : String :=
  Base.Sha256.digest s!"{Base.Sha256.digest png}  png\n{Base.Sha256.digest text}  txt\n".toUTF8

/-- Judge hook: a stub facts entry, through the production computation. -/
def unitReadSetProbe (tree scratch : System.FilePath) (unitRef unitName : String) :
    IO (Except String (Array (String × String))) := do
  IO.FS.createDirAll scratch
  let graph ← match ← dumpReadGraph tree scratch with | .error e => return .error e | .ok g => pure g
  let gm ← match parseGraphMap graph with | .error e => return .error e | .ok g => pure g
  let entry : Base.Value := .dict #[(Base.str "ref", Base.vs unitRef), (Base.str "name", Base.vs unitName)]
  let byRef := ({} : Std.HashMap String Base.Value).insert unitRef entry
  let byName := ({} : Std.HashMap String String).insert ("Elements." ++ unitName) unitRef
  let u : BookIUnit := ⟨(unitRef.splitOn ".").getLast!.toNat?.getD 1, unitRef,
    .dict #[(Base.str "charter", .dict #[(Base.str "owns", .list #[])])]⟩
  match ← unitManifest tree u 1 byRef byName gm {} none .none (some "gate") with
  | .error e => return .error e
  | .ok m => return .ok ((m.toArray.filter fun (k, _) =>
      k.startsWith "axiom:" || k.startsWith "stmt:" || k.startsWith "decl:").qsort (fun a b => a.1 < b.1))
-- bz end
end V1
