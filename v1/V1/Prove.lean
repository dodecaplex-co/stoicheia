import V1.Common

namespace V1

def diffAxioms (locked actual : List String) : List String × List String :=
  let extra := actual.filter fun a => !locked.contains a
  let missing := locked.filter fun l => !actual.contains l
  (extra, missing)

theorem diffAxioms_self_empty (xs : List String) : diffAxioms xs xs = ([], []) := by
  simp [diffAxioms]

theorem mem_extra_of_diff {locked actual : List String} {x : String} :
    x ∈ (diffAxioms locked actual).1 ↔ x ∈ actual ∧ x ∉ locked := by
  simp [diffAxioms, List.mem_filter]

theorem mem_missing_of_diff {locked actual : List String} {x : String} :
    x ∈ (diffAxioms locked actual).2 ↔ x ∈ locked ∧ x ∉ actual := by
  simp [diffAxioms, List.mem_filter]

def containsSorryWarning (s : String) : Bool :=
  (s.splitOn "uses 'sorry'").length > 1 ||
  (s.splitOn "uses `sorry`").length > 1 ||
  (s.splitOn "sorryAx").length > 1

def hasReleaseIRed (s : String) : Bool :=
  (s.splitOn "\n").any fun line =>
    line.startsWith "RELEASE-I " && (line.splitOn " RED ").length > 1

structure ReleaseIFinding where
  cond : String
  ref : String
  baseRef : String
  msg : String
  deriving Repr, BEq, Inhabited

structure ReleaseISummaryRow where
  cond : String
  green : Nat
  red : Nat
  deriving Repr, BEq, Inhabited

structure ReleaseIReport where
  exitZero : Bool
  timedOut : Bool := false
  sawDataLine : Bool := false
  sawFinalGreen : Bool := false
  sawFinalRed : Bool := false
  sawL9Modules : Bool := false
  summaries : Std.HashMap String ReleaseISummaryRow := {}
  entryCondVerdicts : Std.HashMap String (Std.HashMap String Bool) := {}
  unitCondVerdicts : Std.HashMap String (Std.HashMap String Bool) := {}
  globalFails : Array ReleaseIFinding := #[]
  unitFails : Std.HashMap String (Array ReleaseIFinding) := {}
  protocolErrs : Array String := #[]
  deriving Inhabited

private def releaseIConds : Array String := #["L2", "L3", "L4", "L5", "L6", "L7", "L8", "L9"]

private def isBookRef (baseRef : String) : Bool :=
  baseRef.startsWith "I." || baseRef.startsWith "II." || baseRef.startsWith "III."

private def splitFirst (s sep : String) : Option (String × String) :=
  match s.splitOn sep with
  | lhs :: rhs :: rest => some (lhs, sep.intercalate (rhs :: rest))
  | _ => none

def tailLines (s : String) (n : Nat := 30) : String :=
  let ls := (s.splitOn "\n").toArray
  let start := if ls.size > n then ls.size - n else 0
  String.intercalate "\n" (ls.extract start ls.size).toList

def parseReleaseIOutput (rCode : UInt32) (log : String) (expectedEntries : Array String := #[]) : ReleaseIReport := Id.run do
  let exitZero := rCode == 0
  let mut sawDataLine := false
  let mut finalGreenCount : Nat := 0
  let mut finalRedCount : Nat := 0
  let mut sawAnyTerminal := false
  let mut sawContentAfterTerminal := false
  let mut sawL9ModulesCount : Nat := 0
  let mut summaries : Std.HashMap String ReleaseISummaryRow := {}
  let mut entryCondVerdicts : Std.HashMap String (Std.HashMap String Bool) := {}
  let mut unitCondVerdicts : Std.HashMap String (Std.HashMap String Bool) := {}
  let mut globalFails : Array ReleaseIFinding := #[]
  let mut unitFails : Std.HashMap String (Array ReleaseIFinding) := {}
  let mut protocolErrs : Array String := #[]
  let mut countedGreen : Std.HashMap String Nat := {}
  let mut countedRed : Std.HashMap String Nat := {}
  let mut seenPairs : Std.HashSet String := {}
  let mut expectedSet : Std.HashSet String := {}
  let mut expectedUniq : Array String := #[]
  for er in expectedEntries do
    if !expectedSet.contains er then
      expectedSet := expectedSet.insert er
      expectedUniq := expectedUniq.push er

  let recordCond := fun (cond key : String) (ok : Bool)
      (m : Std.HashMap String (Std.HashMap String Bool)) =>
    let inner := m.getD key {}
    let prev := inner.getD cond true
    m.insert key (inner.insert cond (prev && ok))

  for rawLine in (log.replace "\r\n" "\n").splitOn "\n" do
    let line := trimStr rawLine
    if line.isEmpty then continue
    if sawAnyTerminal then
      sawContentAfterTerminal := true
    if line.startsWith "RELEASE-I: GREEN:" then
      finalGreenCount := finalGreenCount + 1
      sawAnyTerminal := true
      continue
    if (line.splitOn "RELEASE-I: RED:").length > 1 then
      finalRedCount := finalRedCount + 1
      sawAnyTerminal := true
      continue
    if !line.startsWith "RELEASE-I " then continue
    if line.startsWith "RELEASE-I DATA " then
      sawDataLine := true
      continue
    if line.startsWith "RELEASE-I NOTE " then
      continue
    if line.startsWith "RELEASE-I SUMMARY " then
      let ws := ((String.ofList (line.toList.drop 18)).splitOn " ").filter (!·.isEmpty)
      match ws with
      | [cond, gStr, "GREEN", rStr, "RED"] =>
        if !releaseIConds.contains cond then
          protocolErrs := protocolErrs.push s!"ReleaseI protocol error: unknown summary condition '{cond}'"
        else if summaries.contains cond then
          protocolErrs := protocolErrs.push s!"ReleaseI protocol error: duplicate SUMMARY for {cond}"
        else
          match gStr.toNat?, rStr.toNat? with
          | some g, some r =>
            summaries := summaries.insert cond { cond, green := g, red := r }
          | _, _ =>
            protocolErrs := protocolErrs.push s!"ReleaseI protocol error: malformed SUMMARY counts on '{line}'"
      | _ =>
        protocolErrs := protocolErrs.push s!"ReleaseI protocol error: malformed SUMMARY line '{line}'"
      continue

    let parsedLine? : Option (String × Bool × String) :=
      match splitFirst line " GREEN ", splitFirst line " RED " with
      | some (lg, rg), some (lr, rr) =>
        if lg.length < lr.length then some (lg, true, rg) else some (lr, false, rr)
      | some (lg, rg), none => some (lg, true, rg)
      | none, some (lr, rr) => some (lr, false, rr)
      | none, none => none
    match parsedLine? with
    | none =>
      protocolErrs := protocolErrs.push s!"ReleaseI protocol error: unrecognized RELEASE-I line '{line}'"
    | some (lhs, ok, evidence) =>
      let rest := trimStr (String.ofList (lhs.toList.drop 10))
      let ws := (rest.splitOn " ").filter (!·.isEmpty)
      match ws with
      | cond :: refParts =>
        if !releaseIConds.contains cond || refParts.isEmpty then
          protocolErrs := protocolErrs.push s!"ReleaseI protocol error: malformed condition/ref '{rest}'"
        else
          let ref := String.intercalate " " refParts
          let baseRef := (ref.splitOn " ").headD ref
          let pairKey := cond ++ "\t" ++ ref
          if seenPairs.contains pairKey then
            protocolErrs := protocolErrs.push s!"ReleaseI protocol error: duplicate verdict for {cond} {ref}"
          else
            seenPairs := seenPairs.insert pairKey
          if ok then
            countedGreen := countedGreen.insert cond (countedGreen.getD cond 0 + 1)
          else
            countedRed := countedRed.insert cond (countedRed.getD cond 0 + 1)
          if ref == "modules" then
            if cond != "L9" then
              protocolErrs := protocolErrs.push s!"ReleaseI protocol error: unexpected condition '{cond}' for modules"
            else
              sawL9ModulesCount := sawL9ModulesCount + 1
            if !ok then
              globalFails := globalFails.push { cond, ref, baseRef := ref, msg := s!"{cond} {ref}: {evidence}" }
          else if !isBookRef baseRef then
            if !expectedSet.isEmpty && !expectedSet.contains ref then
              protocolErrs := protocolErrs.push s!"ReleaseI protocol error: unknown entry '{ref}' for {cond}"
            if !ok then
              globalFails := globalFails.push { cond, ref, baseRef := ref, msg := s!"{cond} {ref}: {evidence}" }
          else
            if !expectedSet.isEmpty && !expectedSet.contains ref then
              if ok || cond != "L2" then
                protocolErrs := protocolErrs.push s!"ReleaseI protocol error: unknown entry '{ref}' for {cond}"
            entryCondVerdicts := recordCond cond ref ok entryCondVerdicts
            unitCondVerdicts := recordCond cond baseRef ok unitCondVerdicts
            if !ok then
              let f : ReleaseIFinding := { cond, ref, baseRef, msg := s!"{cond} {ref}: {evidence}" }
              unitFails := unitFails.insert baseRef ((unitFails.getD baseRef #[]).push f)
      | [] =>
        protocolErrs := protocolErrs.push s!"ReleaseI protocol error: missing condition on '{line}'"

  let sawL9Modules := sawL9ModulesCount == 1
  if sawL9ModulesCount == 0 then
    protocolErrs := protocolErrs.push "ReleaseI protocol error: missing L9 modules line"
  else if sawL9ModulesCount > 1 then
    protocolErrs := protocolErrs.push s!"ReleaseI protocol error: duplicate L9 modules line ({sawL9ModulesCount})"

  for cond in releaseIConds do
    match summaries[cond]? with
    | none =>
      protocolErrs := protocolErrs.push s!"ReleaseI protocol error: missing RELEASE-I SUMMARY for {cond}"
    | some row =>
      let cg := countedGreen.getD cond 0
      let cr := countedRed.getD cond 0
      if row.green != cg || row.red != cr then
        protocolErrs := protocolErrs.push s!"ReleaseI protocol error: {cond} SUMMARY ({row.green}G/{row.red}R) != lines ({cg}G/{cr}R)"

  if let some l2 := summaries["L2"]? then
    if l2.green + l2.red == 0 then
      protocolErrs := protocolErrs.push "ReleaseI protocol error: L2 evaluated 0 entries"
    else if l2.green > 0 then
      for cond in #["L3", "L4", "L5", "L6", "L7", "L8", "L9"] do
        if let some row := summaries[cond]? then
          if row.green + row.red == 0 then
            protocolErrs := protocolErrs.push s!"ReleaseI protocol error: {cond} evaluated 0 entries despite {l2.green} L2 GREEN entries"

  let sawFinalGreen := finalGreenCount > 0
  let sawFinalRed := finalRedCount > 0
  if finalGreenCount + finalRedCount != 1 then
    protocolErrs := protocolErrs.push s!"ReleaseI protocol error: expected exactly one terminal verdict, found {finalGreenCount} GREEN and {finalRedCount} RED"
  if sawContentAfterTerminal then
    protocolErrs := protocolErrs.push "ReleaseI protocol error: terminal verdict must be the final line"

  if exitZero then
    if finalGreenCount != 1 || finalRedCount != 0 then
      protocolErrs := protocolErrs.push "ReleaseI protocol error: exit 0 without unique terminal RELEASE-I: GREEN line"
    if !globalFails.isEmpty || !unitFails.isEmpty then
      protocolErrs := protocolErrs.push "ReleaseI protocol error: exit 0 despite RED findings"
    for cond in releaseIConds do
      if let some row := summaries[cond]? then
        if row.red > 0 then
          protocolErrs := protocolErrs.push s!"ReleaseI protocol error: exit 0 despite {cond} having {row.red} RED"
  else
    if finalGreenCount > 0 then
      protocolErrs := protocolErrs.push "ReleaseI protocol error: non-zero exit with RELEASE-I: GREEN terminal verdict"
    else if finalRedCount == 0 && globalFails.isEmpty && unitFails.isEmpty && protocolErrs.isEmpty then
      protocolErrs := protocolErrs.push s!"Certificate/ReleaseI.lean failed without structured RED findings: {tailLines log 10}"
    else if finalRedCount > 0 && globalFails.isEmpty && unitFails.isEmpty && protocolErrs.isEmpty then
      protocolErrs := protocolErrs.push "ReleaseI protocol error: terminal RELEASE-I: RED verdict without failing condition lines"

  for eRef in expectedUniq do
    let baseRef := (eRef.splitOn " ").headD eRef
    match entryCondVerdicts[eRef]? with
    | none =>
      let msg := s!"ReleaseI protocol error: missing L2..L9 verdicts for entry '{eRef}'"
      protocolErrs := protocolErrs.push msg
      unitFails := unitFails.insert baseRef ((unitFails.getD baseRef #[]).push { cond := "protocol", ref := eRef, baseRef, msg })
    | some conds =>
      if !conds.contains "L2" then
        let msg := s!"ReleaseI protocol error: missing L2 verdict for entry '{eRef}'"
        protocolErrs := protocolErrs.push msg
        unitFails := unitFails.insert baseRef ((unitFails.getD baseRef #[]).push { cond := "protocol", ref := eRef, baseRef, msg })
      else if conds.getD "L2" false then
        let mut missingConds : Array String := #[]
        for c in #["L3", "L4", "L5", "L6", "L7", "L8", "L9"] do
          if !conds.contains c then missingConds := missingConds.push c
        if !missingConds.isEmpty then
          let msg := s!"ReleaseI protocol error: entry '{eRef}' missing verdicts for {String.intercalate ", " missingConds.toList}"
          protocolErrs := protocolErrs.push msg
          unitFails := unitFails.insert baseRef ((unitFails.getD baseRef #[]).push { cond := "protocol", ref := eRef, baseRef, msg })

  return {
    exitZero, timedOut := false, sawDataLine, sawFinalGreen, sawFinalRed, sawL9Modules,
    summaries, entryCondVerdicts, unitCondVerdicts, globalFails, unitFails, protocolErrs
  }

def frozenBindersSchema : String := "stoicheia.release-i-binders/1"

structure FrozenBinderEntry where
  ref : String
  name : String
  binders : String
  deriving Repr, BEq, Inhabited

structure FrozenBindersData where
  provenance : String := ""
  entries : Std.HashMap String FrozenBinderEntry := {}
  order : Array String := #[]
  deriving Inhabited

private def frozenBindersFileError (p : System.FilePath) : IO (Option String) := do
  let kind ← try pure (← p.symlinkMetadata).type catch e =>
    match e with
    | .noFileOrDirectory .. => return some s!"missing frozen binder map: {p}"
    | _ => return some s!"cannot read {p}: {e}"
  if kind != .file then return some s!"cannot read {p}: symlink or special file"
  return none

def parseFrozenBindersToml (p : System.FilePath) : IO (Except String FrozenBindersData) := do
  if let some err ← frozenBindersFileError p then return .error err
  let text ← match ← readUtf8File p with
    | .ok s => pure s
    | .error e => return .error e
  if (trimStr text).isEmpty then return .error s!"empty frozen binder map: {p}"
  let doc ← match parseTomlStr text with
    | .ok d => pure d
    | .error e => return .error s!"{p}: {e}"
  let some schemaStr := valFieldStr? doc "schema"
    | return .error s!"{p}: missing required schema = \"{frozenBindersSchema}\""
  if schemaStr != frozenBindersSchema then
    return .error s!"{p}: unsupported schema '{schemaStr}' (expected '{frozenBindersSchema}')"
  let some arr := valField? doc "entry" >>= valList?
    | return .error s!"{p}: missing [[entry]] array"
  if arr.isEmpty then
    return .error s!"{p}: [[entry]] array must not be empty"
  let provenance := (valFieldStr? doc "provenance").getD ""
  let mut entries : Std.HashMap String FrozenBinderEntry := {}
  let mut order : Array String := #[]
  for idx in [:arr.size] do
    let ev := arr[idx]!
    let some ref := valFieldStr? ev "ref"
      | return .error s!"{p}: entry[{idx}] missing string 'ref'"
    let refT := trimStr ref
    if refT.isEmpty then
      return .error s!"{p}: entry[{idx}] has empty 'ref'"
    if entries.contains refT then
      return .error s!"{p}: duplicate frozen binder entry '{refT}'"
    let some name := valFieldStr? ev "name"
      | return .error s!"{p}: entry[{idx}] ({refT}) missing string 'name'"
    let nameT := trimStr name
    if nameT.isEmpty then
      return .error s!"{p}: entry[{idx}] ({refT}) has empty 'name'"
    let some binders := valFieldStr? ev "binders"
      | return .error s!"{p}: entry[{idx}] ({refT}) missing string 'binders'"
    entries := entries.insert refT { ref := refT, name := nameT, binders }
    order := order.push refT
  return .ok { provenance, entries, order }

private def checkerInstalledBindersCands (appPathOverride? : Option System.FilePath := none) :
    IO (Array System.FilePath) := do
  let app ← match appPathOverride? with
    | some p => pure p
    | none =>
      try IO.appPath catch _ => return #[]
  let appReal ← try IO.FS.realPath app catch _ => pure app
  let mut cands : Array System.FilePath := #[]
  if let some p1 := appReal.parent then
    cands := cands.push (p1 / "chain/RELEASE-I-BINDERS.toml")
    if p1.fileName == some "bin" then
      if let some p2 := p1.parent then
        cands := cands.push (p2 / "chain/RELEASE-I-BINDERS.toml")
        if p2.fileName == some "build" then
          if let some p3 := p2.parent then
            if p3.fileName == some ".lake" then
              if let some p4 := p3.parent then
                cands := cands.push (p4 / "chain/RELEASE-I-BINDERS.toml")
  return cands

def resolveFrozenBindersPath (tree? bindersOpt? : Option System.FilePath := none)
    (allowTreeLocal : Bool := false)
    (appPathOverride? : Option System.FilePath := none) : IO (Except String System.FilePath) := do
  match bindersOpt? with
  | some p =>
    if let some err ← frozenBindersFileError p then return .error err
    return .ok p
  | none =>
    let mut cands : Array System.FilePath := #[]
    if allowTreeLocal then
      if let some tree := tree? then
        cands := cands.push (tree / "Certificate/release-i-binders.toml")
    for ap in ← checkerInstalledBindersCands appPathOverride? do
      cands := cands.push ap
    if allowTreeLocal then
      cands := cands.push (System.FilePath.mk "v1/chain/RELEASE-I-BINDERS.toml")
      cands := cands.push (System.FilePath.mk "chain/RELEASE-I-BINDERS.toml")
    for c in cands do
      match ← frozenBindersFileError c with
      | none => return .ok c
      | some err =>
        if !err.startsWith "missing frozen binder" then return .error err
    return .error "missing frozen binder approval map in checker installation (pass --binders FILE)"

structure FrozenBinderIssue where
  ref : String
  msg : String
  deriving Repr, BEq, Inhabited

def normalizeElementsName (nm : String) : String :=
  if nm.startsWith "Elements." then nm else "Elements." ++ nm

/-- Authoritative frozen-binder validation shared by `v1 prove` and `v1 chain` E02:
    compares binder signatures extracted strictly from each approved `FrozenBinderEntry.name`
    (independent of `facts.json`) and, when fresh facts are available (`factsReady`), requires
    each entry's `facts.json` reference/name mapping to be present and agree with approval. -/
def validateFrozenBinders (fb : FrozenBindersData) (checkRefs : Array String)
    (frozenStmtBinders : Std.HashMap String String)
    (factsNameByRef : Std.HashMap String String)
    (factsReady : Bool := true) : Array FrozenBinderIssue := Id.run do
  let mut issues : Array FrozenBinderIssue := #[]
  for eRef in checkRefs do
    match fb.entries[eRef]? with
    | none =>
      issues := issues.push {
        ref := eRef
        msg := s!"L7 {eRef}: no frozen binder record in approval map"
      }
    | some fEnt =>
      let mut reasons : Array String := #[]
      if factsReady then
        match factsNameByRef[eRef]? with
        | none =>
          reasons := reasons.push s!"missing facts reference/name mapping for '{eRef}' (approved is '{fEnt.name}')"
        | some rawFactsNm =>
          let factsFull := normalizeElementsName (trimStr rawFactsNm)
          if factsFull != fEnt.name then
            reasons := reasons.push s!"facts reference/name disagreement (facts maps '{eRef}' to '{factsFull}', approved is '{fEnt.name}')"
      match frozenStmtBinders[eRef]? with
      | none =>
        reasons := reasons.push s!"missing extracted statement binder signature for '{fEnt.name}'"
      | some actualSig =>
        if actualSig != fEnt.binders then
          reasons := reasons.push "statement binder signature differs from frozen approval"
      if !reasons.isEmpty then
        issues := issues.push {
          ref := eRef
          msg := s!"L7 {eRef}: {String.intercalate "; " reasons.toList}"
        }
  return issues

structure LockData where
  axioms : Array (String × String)
  vocabulary? : Option (Array (String × String)) := none
  deriving Inhabited

private def parseStringTable (lockPath : System.FilePath) (tblName : String)
    (v : Base.Value) : Except String (Array (String × String)) := do
  let some pairs := valDict? v
    | throw s!"{lockPath}: [{tblName}] is not a table"
  let mut out := #[]
  for (k, fv) in pairs do
    match valStr? fv with
    | some t => out := out.push (k, t)
    | none => throw s!"{lockPath}: [{tblName}].{k} is not a string"
  return out

def parseLockData (lockPath : System.FilePath) : IO (Except String LockData) := do
  let parent := lockPath.parent.getD "."
  let name := lockPath.fileName.getD ""
  let (root, rel) :=
    if parent.fileName == some "Certificate" then
      (parent.parent.getD ".", "Certificate/" ++ name)
    else (parent, name)
  match ← readTreeUtf8 root rel with
  | .error e => return .error e
  | .ok text =>
    match parseTomlStr text with
    | .error e => return .error e
    | .ok doc =>
      let some axVal := valField? doc "axioms"
        | return .error s!"{lockPath}: missing [axioms] table"
      let axioms ← match parseStringTable lockPath "axioms" axVal with
        | .ok ps => pure ps
        | .error e => return .error e
      let vocabulary? ← match valField? doc "vocabulary" with
        | none => pure none
        | some vv =>
          match parseStringTable lockPath "vocabulary" vv with
          | .ok ps => pure (some ps)
          | .error e => return .error e
      return .ok { axioms, vocabulary? }

structure ShippedTargets where
  buildModules : Array String
  checkerRoots : Array String
  deriving Inhabited

private def pushUnique (arr : Array String) (x : String) : Array String :=
  if arr.contains x then arr else arr.push x

def discoverShippedTargets (work : System.FilePath) : IO (Except String ShippedTargets) := do
  let mut libSpecs : Array (String × String) := #[] -- (libName, srcDir)
  let tomlPath := work / "lakefile.toml"
  if ← isRegularFile tomlPath then
    let txt ← match ← readUtf8File tomlPath with
      | .ok s => pure s
      | .error e => return .error e
    let doc ← match parseTomlStr txt with
      | .ok v => pure v
      | .error e => return .error s!"{tomlPath}: {e}"
    let pkgSrc := (valFieldStr? doc "srcDir").getD "."
    if let some libs := valField? doc "lean_lib" >>= valList? then
      for libVal in libs do
        if let some name := valFieldStr? libVal "name" then
          let srcDir := (valFieldStr? libVal "srcDir").getD pkgSrc
          libSpecs := libSpecs.push (name, srcDir)
          if let some roots := valField? libVal "roots" >>= valList? then
            for rv in roots do
              if let some rName := valStr? rv then
                libSpecs := libSpecs.push (rName, srcDir)
  else
    for fallback in #["Elements", "Audit", "Staging"] do
      if (← isRegularFile (work / s!"{fallback}.lean")) || (← isPathDir (work / fallback)) then
        libSpecs := libSpecs.push (fallback, ".")

  if libSpecs.isEmpty then
    libSpecs := #[("Elements", ".")]

  let mut buildModules : Array String := #[]
  let mut checkerRoots : Array String := #[]
  for (libName, srcDir) in libSpecs do
    let base := if srcDir.isEmpty || srcDir == "." then work else work / srcDir
    let rootLean := base / s!"{libName}.lean"
    let hasRoot ← isRegularFile rootLean
    if hasRoot then
      buildModules := pushUnique buildModules libName
      checkerRoots := pushUnique checkerRoots libName
    let subDir := base / libName
    if ← isPathDir subDir then
      let rels ← walkRegularFiles subDir defaultSkipDirs
      for rel in rels do
        if rel.endsWith ".lean" then
          let stem := String.ofList (rel.toList.dropLast.dropLast.dropLast.dropLast.dropLast)
          let modName := libName ++ "." ++ (stem.replace "/" ".")
          buildModules := pushUnique buildModules modName
          -- A library root need not import every shipped file. Check all of them.
          checkerRoots := pushUnique checkerRoots modName
  if buildModules.isEmpty then
    return .error s!"no shipped Lean modules found in {work}"
  return .ok { buildModules, checkerRoots }

private def escapeLeanStr (s : String) : String :=
  (s.replace "\\" "\\\\").replace "\"" "\\\""

def mkProveAuditSource (modules : Array String) (outPath : System.FilePath)
    (frozenPairs : Array (String × String) := #[]) : String :=
  let imports := modules.toList.map fun m => s!"import {m}"
  let frozenListStr := "[" ++ String.intercalate ", " (frozenPairs.toList.map fun (r, n) =>
    s!"(\"{escapeLeanStr r}\", \"{escapeLeanStr n}\")") ++ "]"
  String.intercalate "\n" ([
    "import Lean"
  ] ++ imports ++ [
    "open Lean in",
    "def v1PrintOptions (o : Options) : Options :=",
    "  o |>.setBool `pp.notation false |>.setBool `pp.fullNames true",
    "    |>.setBool `pp.funBinderTypes true |>.setBool `pp.fieldNotation false",
    "    |>.setBool `pp.structureInstances false |>.set `format.width (100000 : Nat)",
    "open Lean in",
    "def v1NormBinderName (n : Name) : String :=",
    "  if n.isAnonymous || n.hasMacroScopes then \"_\" else n.toString",
    "open Lean in",
    "partial def v1BinderSig : Expr → String",
    "  | .forallE n d b bi =>",
    "    let biTag := match bi with",
    "      | .default => \"()\" | .implicit => \"{}\" | .strictImplicit => \"⦃⦄\" | .instImplicit => \"[]\"",
    "    s!\"∀[{biTag}:{v1NormBinderName n}]({v1BinderSig d})({v1BinderSig b})\"",
    "  | .lam n d b bi =>",
    "    let biTag := match bi with",
    "      | .default => \"()\" | .implicit => \"{}\" | .strictImplicit => \"⦃⦄\" | .instImplicit => \"[]\"",
    "    s!\"λ[{biTag}:{v1NormBinderName n}]({v1BinderSig d})({v1BinderSig b})\"",
    "  | .letE n t v b _ =>",
    "    s!\"let[{v1NormBinderName n}]({v1BinderSig t})({v1BinderSig v})({v1BinderSig b})\"",
    "  | .app f a =>",
    "    let sf := v1BinderSig f",
    "    let sa := v1BinderSig a",
    "    if sf.isEmpty then sa else if sa.isEmpty then sf else s!\"({sf} {sa})\"",
    "  | .mdata _ e => v1BinderSig e",
    "  | .proj _ _ e => v1BinderSig e",
    "  | _ => \"\"",
    "open Lean in",
    "def v1OneLine (s : String) : String := Id.run do",
    "  let mut out := \"\"",
    "  let mut space := false",
    "  for c in s.toList do",
    "    if c.isWhitespace then space := true",
    "    else",
    "      if space && !out.isEmpty then out := out.push ' '",
    "      out := out.push c; space := false",
    "  return out",
    "open Lean in",
    "unsafe def v1RunProveAudit : Elab.Command.CommandElabM Unit := do",
    "  let env ← getEnv",
    "  let lib ← IO.FS.realPath (← getLibDir (← getBuildDir))",
    "  let mut toolchain : NameSet := {}",
    "  for mod in env.header.moduleNames do",
    "    unless [`Init, `Std, `Lean, `Lake].any (·.isPrefixOf mod) do continue",
    "    let file ← IO.FS.realPath (← findOLean mod)",
    "    if lib.components.isPrefixOf file.components then",
    "      toolchain := toolchain.insert mod",
    "  let mut declaredAxNames : NameSet := {}",
    "  let mut declaredAxioms : Array (String × String) := #[]",
    "  let mut directSorry : Array String := #[]",
    "  let mut directSorrySeen : NameSet := {}",
    "  let mut todo : Array Name := #[]",
    "  for i in [:env.header.moduleNames.size] do",
    "    let mod := env.header.moduleNames[i]!",
    "    if toolchain.contains mod then continue",
    "    if h : i < env.header.moduleData.size then",
    "      for n in env.header.moduleData[i].constNames do",
    "        let some ci := env.find? n | continue",
    "        todo := todo.push n",
    "        let disp := if isPrivateName n then (privateToUserName n).toString else n.toString",
    "        let usedTy := ci.type.getUsedConstants",
    "        let usedVal := match ci.value? (allowOpaque := true) with",
    "          | some v => v.getUsedConstants",
    "          | none => #[]",
    "        if usedTy.contains ``sorryAx || usedVal.contains ``sorryAx then",
    "          if !directSorrySeen.contains n then",
    "            directSorrySeen := directSorrySeen.insert n",
    "            directSorry := directSorry.push disp",
    "        if ci.isAxiom then",
    "          declaredAxNames := declaredAxNames.insert n",
    "          let s := n.toString",
    "          let axKey := if (`Elements).isPrefixOf mod && s.startsWith \"Elements.\" then",
    "              String.ofList (s.toList.drop 9)",
    "            else s",
    "          let tyStr ← Elab.Command.liftTermElabM <| withOptions v1PrintOptions do",
    "            return v1OneLine ((← Meta.ppExpr ci.type).pretty 100000)",
    "          declaredAxioms := declaredAxioms.push (axKey, tyStr)",
    "  let leanFound : List Name := [``propext, ``Classical.choice, ``Quot.sound]",
    "  let mut visited : NameSet := {}",
    "  let mut reachedSorry := false",
    "  let mut extraReached : Array String := #[]",
    "  let mut extraSeen : NameSet := {}",
    "  while h : todo.size > 0 do",
    "    let c := todo.back",
    "    todo := todo.pop",
    "    if visited.contains c then continue",
    "    visited := visited.insert c",
    "    if c == ``sorryAx then",
    "      reachedSorry := true",
    "      continue",
    "    let some ci := env.find? c | continue",
    "    if let some idx := env.getModuleIdxFor? c then",
    "      if toolchain.contains env.header.moduleNames[idx.toNat]! then",
    "        if ci.isAxiom && !leanFound.contains c && !declaredAxNames.contains c && !extraSeen.contains c then",
    "          extraSeen := extraSeen.insert c",
    "          extraReached := extraReached.push c.toString",
    "        continue",
    "    if ci.isAxiom && !leanFound.contains c && !declaredAxNames.contains c && !extraSeen.contains c then",
    "      extraSeen := extraSeen.insert c",
    "      extraReached := extraReached.push c.toString",
    "    todo := todo ++ ci.type.getUsedConstants",
    "    match ci with",
    "    | .defnInfo v => todo := todo ++ v.value.getUsedConstants",
    "    | .thmInfo v => todo := todo ++ v.value.getUsedConstants",
    "    | .opaqueInfo v => todo := todo ++ v.value.getUsedConstants",
    "    | .inductInfo v => todo := todo ++ v.ctors.toArray",
    "    | .ctorInfo v => todo := todo ++ #[v.induct]",
    "    | _ => pure ()",
    "  let mut frozenBinders : Array (String × Json) := #[]",
    "  let mut seenFrozenRef : Std.HashSet String := {}",
    "  let mut allEntryPairs : Array (String × Name) := #[]",
    "  let mut bookIEntries : Array String := #[]",
    "  let mut seenEntryRef : Std.HashSet String := {}",
    s!"  for (ref, nmStr) in ({frozenListStr} : List (String × String)) do",
    "    if !seenFrozenRef.contains ref then",
    "      seenFrozenRef := seenFrozenRef.insert ref",
    "      let nm := (nmStr.splitOn \".\").foldl Name.str Name.anonymous",
    "      if let some ci := env.find? nm then",
    "        frozenBinders := frozenBinders.push (ref, Json.str (v1BinderSig ci.type))",
    "      if !seenEntryRef.contains ref then",
    "        seenEntryRef := seenEntryRef.insert ref",
    "        allEntryPairs := allEntryPairs.push (ref, nm)",
    "  for pn in [1:49] do",
    "    let pNm := Name.mkStr3 \"Elements\" \"BookI\" s!\"Prop{pn}\"",
    "    if env.contains pNm then",
    "      let r := s!\"I.{pn}\"",
    "      if !bookIEntries.contains r then bookIEntries := bookIEntries.push r",
    "      if !seenEntryRef.contains r then seenEntryRef := seenEntryRef.insert r; allEntryPairs := allEntryPairs.push (r, pNm)",
    "    let porNm := Name.str pNm \"porism\"",
    "    if env.contains porNm then",
    "      let r := s!\"I.{pn} Por.\"",
    "      if !bookIEntries.contains r then bookIEntries := bookIEntries.push r",
    "      if !seenEntryRef.contains r then seenEntryRef := seenEntryRef.insert r; allEntryPairs := allEntryPairs.push (r, porNm)",
    "  if env.contains `Elements.companions then",
    "    let compList ← Elab.Command.liftTermElabM do",
    "      unsafe Meta.evalExpr (List (Name × String)) (mkApp (mkConst ``List [Level.zero]) (mkApp2 (mkConst ``Prod [Level.zero, Level.zero]) (mkConst ``Name) (mkConst ``String))) (mkConst `Elements.companions)",
    "    for (c, r) in compList do",
    "      if (`Elements.BookI).isPrefixOf c then",
    "        if !bookIEntries.contains r then bookIEntries := bookIEntries.push r",
    "        if !seenEntryRef.contains r then seenEntryRef := seenEntryRef.insert r; allEntryPairs := allEntryPairs.push (r, c)",
    "  let mut entryBinders : Array (String × Json) := #[]",
    "  for (ref, nm) in allEntryPairs do",
    "    if let some ci := env.find? nm then",
    "      entryBinders := entryBinders.push (ref, Json.str (v1BinderSig ci.type))",
    "  let obj := Json.mkObj [",
    "    (\"sorry_decls\", Json.arr ((directSorry.qsort (· < ·)).map Json.str)),",
    "    (\"reached_sorry\", Json.bool reachedSorry),",
    "    (\"declared_axioms\", Json.mkObj ((declaredAxioms.qsort (fun a b => a.1 < b.1)).toList.map fun (k, v) => (k, Json.str v))),",
    "    (\"extra_reached_axioms\", Json.arr ((extraReached.qsort (· < ·)).map Json.str)),",
    "    (\"frozen_stmt_binders\", Json.mkObj frozenBinders.toList),",
    "    (\"entry_stmt_binders\", Json.mkObj entryBinders.toList),",
    "    (\"book_i_entries\", Json.arr (bookIEntries.map Json.str))",
    "  ]",
    s!"  IO.FS.writeFile \"{escapeLeanStr outPath.toString}\" (obj.compress ++ \"\\n\")",
    "",
    "#eval v1RunProveAudit"
  ])

structure EnvAudit where
  sorryDecls : Array String := #[]
  reachedSorry : Bool := false
  declaredAxioms : Array (String × String) := #[]
  extraReachedAxioms : Array String := #[]
  frozenStmtBinders : Std.HashMap String String := {}
  entryStmtBinders : Std.HashMap String String := {}
  bookIEntries : Array String := #[]
  deriving Inhabited

def parseEnvAudit (jsonText : String) : Except String EnvAudit := do
  let doc ← parseJsonStr jsonText
  let sorryDecls := (valField? doc "sorry_decls" >>= valList?).getD #[] |>.filterMap valStr?
  let reachedSorry := (valField? doc "reached_sorry") == some (.bool true)
  let extraReachedAxioms := (valField? doc "extra_reached_axioms" >>= valList?).getD #[] |>.filterMap valStr?
  let some axDict := valField? doc "declared_axioms" >>= valDict?
    | throw "env audit JSON missing declared_axioms"
  let mut declaredAxioms : Array (String × String) := #[]
  for (k, v) in axDict do
    let some t := valStr? v | throw s!"env audit declared_axioms[{k}] is not a string"
    declaredAxioms := declaredAxioms.push (k, t)
  let mut frozenStmtBinders : Std.HashMap String String := {}
  if let some fbDict := valField? doc "frozen_stmt_binders" >>= valDict? then
    for (ref, bv) in fbDict do
      if let some bs := valStr? bv then
        frozenStmtBinders := frozenStmtBinders.insert ref bs
  let mut entryStmtBinders : Std.HashMap String String := {}
  if let some sbDict := valField? doc "entry_stmt_binders" >>= valDict? then
    for (ref, bv) in sbDict do
      if let some bs := valStr? bv then
        entryStmtBinders := entryStmtBinders.insert ref bs
  let bookIEntries := (valField? doc "book_i_entries" >>= valList?).getD #[] |>.filterMap valStr?
  return { sorryDecls, reachedSorry, declaredAxioms, extraReachedAxioms, frozenStmtBinders, entryStmtBinders, bookIEntries }

structure FactsCheck where
  sorryRefs : Array String := #[]
  extraAxioms : Array String := #[]
  missingAxioms : Array String := #[]
  typeMismatches : Array String := #[]
  vocabErrs : Array String := #[]
  actualCount : Nat := 0
  deriving Inhabited

def checkFactsAgainstLock (factsJsonText : String)
    (lockData : LockData) : Except String FactsCheck := do
  let doc ← parseJsonStr factsJsonText
  let some axPairs := valField? doc "axiom_types" >>= valDict?
    | throw "facts.json: missing axiom_types object"
  let some props := valField? doc "propositions" >>= valList?
    | throw "facts.json: missing propositions array"
  if props.isEmpty then
    throw "facts.json: empty propositions array"
  let mut sorryRefs : Array String := #[]
  for entry in props do
    let ref := (valFieldStr? entry "ref").getD "<unknown>"
    let status := (valFieldStr? entry "status").getD ""
    let founds := (valField? entry "lean_foundations" >>= valList?).getD #[]
      |>.filterMap valStr?
    if status == "sketched" || status == "proved-pending" || founds.contains "sorryAx" then
      sorryRefs := sorryRefs.push s!"{ref} ({status})"
  if let some prfPairs := valField? doc "proved_rule_foundations" >>= valDict? then
    for (ruleName, v) in prfPairs do
      let founds := (valList? v).getD #[] |>.filterMap valStr?
      if founds.contains "sorryAx" then
        sorryRefs := sorryRefs.push s!"proved_rule:{ruleName}"
  let mut actualPairs : Array (String × String) := #[]
  for (k, v) in axPairs do
    match valStr? v with
    | some t => actualPairs := actualPairs.push (k, t)
    | none => throw s!"facts.json: axiom_types[{k}] is not a string"
  let lockedNames := (lockData.axioms.map (·.1)).toList
  let actualNames := (actualPairs.map (·.1)).toList
  let (extraL, missingL) := diffAxioms lockedNames actualNames
  let extraAxioms := sortStrs extraL.toArray
  let missingAxioms := sortStrs missingL.toArray
  let mut mismatches : Array String := #[]
  for (name, lType) in lockData.axioms do
    if let some (_, aType) := actualPairs.find? (fun p => p.1 == name) then
      if aType != lType then
        mismatches := mismatches.push name

  let mut vocabErrs : Array String := #[]
  if let some lockedVocab := lockData.vocabulary? then
    match valField? doc "vocabulary" >>= valDict? with
    | none => vocabErrs := vocabErrs.push "facts.json: missing vocabulary object"
    | some vPairs =>
      let mut actualVocab : Array (String × String) := #[]
      for (k, v) in vPairs do
        match valStr? v with
        | some s => actualVocab := actualVocab.push (k, s)
        | none => vocabErrs := vocabErrs.push s!"facts.json: vocabulary[{k}] is not a string"
      let lNames := (lockedVocab.map (·.1)).toList
      let aNames := (actualVocab.map (·.1)).toList
      let (vExtra, vMissing) := diffAxioms lNames aNames
      if !vExtra.isEmpty then
        vocabErrs := vocabErrs.push s!"extra vocabulary outside lock: {String.intercalate ", " (sortStrs vExtra.toArray).toList}"
      if !vMissing.isEmpty then
        vocabErrs := vocabErrs.push s!"missing locked vocabulary: {String.intercalate ", " (sortStrs vMissing.toArray).toList}"
      let mut vMis : Array String := #[]
      for (k, lDef) in lockedVocab do
        if let some (_, aDef) := actualVocab.find? (fun p => p.1 == k) then
          if aDef != lDef then vMis := vMis.push k
      if !vMis.isEmpty then
        vocabErrs := vocabErrs.push s!"vocabulary definition mismatches: {String.intercalate ", " (sortStrs vMis).toList}"

  return {
    sorryRefs
    extraAxioms
    missingAxioms
    typeMismatches := sortStrs mismatches
    vocabErrs
    actualCount := actualPairs.size
  }

structure KernelCheckRes where
  outcomes : Array (String × StepOutcome) := #[]
  deriving Repr, BEq, Inhabited

def KernelCheckRes.failedRoots (r : KernelCheckRes) : Array String :=
  r.outcomes.filterMap fun (root, o) => match o with | .fail _ => some root | _ => none

def KernelCheckRes.timedOutRoots (r : KernelCheckRes) : Array String :=
  r.outcomes.filterMap fun (root, o) => match o with | .timeout _ _ => some root | _ => none

def KernelCheckRes.isOk (r : KernelCheckRes) : Bool :=
  !r.outcomes.isEmpty && r.outcomes.all fun (_, o) => o.isPass

initialize gKernelCheckRuns : IO.Ref Nat ← IO.mkRef 0

def getKernelCheckRuns : IO Nat := gKernelCheckRuns.get

def resetKernelCheckRuns : IO Unit := gKernelCheckRuns.set 0

private def cleanupKernelUmbrella (work : System.FilePath) : IO Unit := do
  let libDir := work / ".lake/build/lib/lean"
  for p in #[
    work / ".v1-kernel-root.lean",
    libDir / "V1KernelRoot.olean",
    libDir / "V1KernelRoot.olean.private",
    libDir / "V1KernelRoot.olean.server",
    libDir / "V1KernelRoot.ilean",
    libDir / "V1KernelRoot.c"
  ] do
    try IO.FS.removeFile p catch _ => pure ()

private def runSingleKernelCheck (lake leanchecker : String) (work : System.FilePath)
    (env : Array (String × Option String)) (roots : Array String)
    (limitMs : Nat) : IO (StepOutcome × String) := do
  gKernelCheckRuns.modify (· + 1)
  if roots.size == 1 then
    let r ← runProcTimed lake #["env", leanchecker, "--fresh", roots[0]!] (some work) env (some limitMs)
    let log := r.stdout ++ "\n" ++ r.stderr
    if r.timedOut then return (.timeout "leanchecker" s!"leanchecker exceeded time limit on {roots[0]!}", log)
    else if r.exitCode == 0 then return (.pass, log)
    else return (.fail s!"leanchecker failed on {roots[0]!}", log)
  let sorted := sortStrs roots
  let resolvedWork ← IO.FS.realPath work
  let srcPath := resolvedWork / ".v1-kernel-root.lean"
  let oleanPath := resolvedWork / ".lake/build/lib/lean/V1KernelRoot.olean"
  cleanupKernelUmbrella resolvedWork
  let src := String.intercalate "\n" (sorted.toList.map fun r => s!"import {r}") ++ "\n"
  IO.FS.writeFile srcPath src
  let t0 ← IO.monoMsNow
  let cRes ← runProcTimed lake #["env", "lean", "-o", oleanPath.toString, srcPath.toString] (some work) env (some limitMs)
  if cRes.timedOut then
    cleanupKernelUmbrella resolvedWork
    return (.timeout "leanchecker" "timeout: kernel umbrella build exceeded time limit", "timeout: kernel umbrella build exceeded time limit")
  if cRes.exitCode != 0 then
    cleanupKernelUmbrella resolvedWork
    return (.fail "kernel umbrella build failed", cRes.stdout ++ "\n" ++ cRes.stderr)
  let elapsed := (← IO.monoMsNow) - t0
  let remMs := if limitMs == 0 then 0 else if elapsed < limitMs then limitMs - elapsed else 1
  let kRes ← runProcTimed lake #["env", leanchecker, "--fresh", "V1KernelRoot"] (some work) env (some remMs)
  cleanupKernelUmbrella resolvedWork
  let log := kRes.stdout ++ "\n" ++ kRes.stderr
  if kRes.timedOut then return (.timeout "leanchecker" "leanchecker exceeded time limit", log)
  else if kRes.exitCode == 0 then return (.pass, log)
  else return (.fail "leanchecker failed", log)

/-- Fresh kernel check on the tree being judged: always runs `leanchecker --fresh` (no cross-run
    or cross-tree cache), combining multiple roots into one umbrella check and preserving per-root
    failures and timeouts together on fallback so a timeout never erases a failure. -/
def runKernelCheck (lake leanchecker : String) (work : System.FilePath)
    (env : Array (String × Option String)) (roots : Array String)
    (timeoutMs? : Option Nat := none) (stepTimeouts : StepTimeouts := {}) : IO KernelCheckRes := do
  if roots.isEmpty then
    return { outcomes := #[("<no-roots>", .fail "no checker roots")] }
  let sorted := sortStrs roots
  let limitMs ← resolveStepTimeoutMs "leanchecker" timeoutMs? stepTimeouts
  let (umbOutcome, log) ← runSingleKernelCheck lake leanchecker work env sorted limitMs
  match umbOutcome with
  | .pass =>
    return { outcomes := sorted.map fun r => (r, .pass) }
  | .timeout step msg =>
    return { outcomes := sorted.map fun r => (r, .timeout step msg) }
  | .fail _ =>
    if sorted.size == 1 then
      eprintln (tailLines log)
      return { outcomes := #[(sorted[0]!, .fail s!"leanchecker failed on {sorted[0]!}")] }
    let mut outcomes : Array (String × StepOutcome) := #[]
    for r in sorted do
      let kRes ← runProcTimed lake #["env", leanchecker, "--fresh", r] (some work) env (some limitMs)
      if kRes.timedOut then
        outcomes := outcomes.push (r, .timeout "leanchecker" s!"leanchecker exceeded time limit on {r}")
      else if kRes.exitCode != 0 then
        eprintln (tailLines (kRes.stdout ++ "\n" ++ kRes.stderr))
        outcomes := outcomes.push (r, .fail s!"leanchecker failed on {r}")
      else
        outcomes := outcomes.push (r, .pass)
    if outcomes.all fun (_, o) => o.isPass then
      eprintln (tailLines log)
      return { outcomes := sorted.map fun r => (r, .fail s!"kernel umbrella check failed ({r})") }
    return { outcomes }

def proveTree (tree : System.FilePath) (workDir? : Option System.FilePath := none)
    (inPlace : Bool := false) (bindersOpt? : Option System.FilePath := none)
    (timeoutMs? : Option Nat := none) (stepTimeouts : StepTimeouts := {}) : IO (Outcome × String) := do
  if !(← isPathDir tree) then
    return (.badInput, s!"not a directory: {tree}")
  let hasLake := (← isRegularFile (tree / "lakefile.toml")) || (← isRegularFile (tree / "lakefile.lean"))
  if !hasLake then
    return (.badInput, s!"missing lakefile in {tree}")
  for req in #["Certificate/ReleaseI.lean", "Certificate/Facts.lean", "Certificate/axioms.lock"] do
    if !(← isRegularFile (tree / req)) then
      return (.badInput, s!"missing {req} in {tree}")
  let lockData ← match ← parseLockData (tree / "Certificate/axioms.lock") with
    | .ok ld => pure ld
    | .error e => return (.badInput, e)
  let (frozenBinders?, frozenBindersErr?) ← match ← resolveFrozenBindersPath (some tree) bindersOpt? false with
    | .error e => pure (none, some e)
    | .ok bp =>
      match ← parseFrozenBindersToml bp with
      | .ok fb => pure (some fb, none)
      | .error e => pure (none, some e)

  let work ← if inPlace then pure tree else do
    let w ← match workDir? with
      | some d => pure d
      | none => defaultWorkDir tree
    if ← workOverlapsTree tree w then
      return (.badInput, s!"work directory overlaps source tree: {w}")
    syncTreeToWork tree w checkerRootSkipDirs true
    pure w

  let targets ← match ← discoverShippedTargets work with
    | .ok ts => pure ts
    | .error e => return (.badInput, e)

  let lake ← resolveTool "lake"
  let leanchecker ← resolveTool "leanchecker"
  let env ← cleanToolEnv

  let buildLimit ← resolveStepTimeoutMs "build" timeoutMs? stepTimeouts
  let bRes ← runProcTimed lake (#["build"] ++ targets.buildModules) (some work) env (some buildLimit)
  let buildLog := bRes.stdout ++ "\n" ++ bRes.stderr
  if bRes.timedOut then
    return (.timeout "build", "unchecked: timeout (lake build exceeded time limit)")
  if bRes.exitCode != 0 then
    eprintln (tailLines buildLog)
    return (.fail, s!"lake build failed (exit {bRes.exitCode})")
  let buildSorry := containsSorryWarning buildLog

  let relLimit ← resolveStepTimeoutMs "release_i" timeoutMs? stepTimeouts
  let rRes ← runProcTimed lake #["env", "lean", "Certificate/ReleaseI.lean"] (some work) env (some relLimit)
  let releaseLog := rRes.stdout ++ "\n" ++ rRes.stderr
  let releaseTimedOut := rRes.timedOut

  let factsPath := work / "facts.json"
  try IO.FS.removeFile factsPath catch _ => pure ()
  let factsLimit ← resolveStepTimeoutMs "facts" timeoutMs? stepTimeouts
  let fRes ← runProcTimed lake #["env", "lean", "Certificate/Facts.lean"] (some work) env (some factsLimit)
  let factsTimedOut := fRes.timedOut
  let factsOk := !factsTimedOut && fRes.exitCode == 0
  if !factsOk && !factsTimedOut then
    eprintln (tailLines (fRes.stdout ++ "\n" ++ fRes.stderr))

  let mut timedOutSteps : Array (String × String) := #[]
  if releaseTimedOut then
    timedOutSteps := timedOutSteps.push ("release_i", "Certificate/ReleaseI.lean exceeded time limit")
  if factsTimedOut then
    timedOutSteps := timedOutSteps.push ("facts", "Certificate/Facts.lean exceeded time limit")

  let mut factsErrs : Array String := #[]
  let mut sorrySet : Std.HashSet String := {}
  let mut extraAxSet : Std.HashSet String := {}
  let mut missingAxSet : Std.HashSet String := {}
  let mut mismatchSet : Std.HashSet String := {}
  let mut actualCount := 0
  let mut expectedBookIEntries : Array String := #[]
  let mut factsNameByRef : Std.HashMap String String := {}
  let mut factsParsedOk := false
  if !factsTimedOut && factsOk then
    match ← readUtf8File factsPath with
    | .error e => factsErrs := factsErrs.push e
    | .ok jtxt =>
      if let .ok fdoc := parseJsonStr jtxt then
        factsParsedOk := true
        if let some props := valField? fdoc "propositions" >>= valList? then
          for pe in props do
            if let some ref := valFieldStr? pe "ref" then
              if ref.startsWith "I." then
                expectedBookIEntries := pushUnique expectedBookIEntries ref
                if let some nm := valFieldStr? pe "name" then
                  factsNameByRef := factsNameByRef.insert ref nm
      match checkFactsAgainstLock jtxt lockData with
      | .error e => factsErrs := factsErrs.push e
      | .ok res =>
        for s in res.sorryRefs do sorrySet := sorrySet.insert s
        for a in res.extraAxioms do extraAxSet := extraAxSet.insert a
        for a in res.missingAxioms do missingAxSet := missingAxSet.insert a
        for a in res.typeMismatches do mismatchSet := mismatchSet.insert a
        factsErrs := factsErrs ++ res.vocabErrs
        actualCount := res.actualCount

  -- Hole 1: extract frozen binder signatures strictly from the approved FrozenBinderEntry.name,
  -- completely independent of facts.json.
  let mut frozenPairs : Array (String × String) := #[]
  if let some fb := frozenBinders? then
    for ref in fb.order do
      expectedBookIEntries := pushUnique expectedBookIEntries ref
      if let some ent := fb.entries[ref]? then
        frozenPairs := frozenPairs.push (ent.ref, ent.name)

  let relRep := if releaseTimedOut then
      { exitZero := false, timedOut := true, protocolErrs := #["timeout: Certificate/ReleaseI.lean exceeded time limit"] }
    else
      parseReleaseIOutput rRes.exitCode releaseLog expectedBookIEntries
  let releaseOk := !releaseTimedOut && relRep.exitZero && relRep.protocolErrs.isEmpty && relRep.globalFails.isEmpty && relRep.unitFails.isEmpty
  if !releaseOk && !releaseTimedOut then
    for pe in relRep.protocolErrs do eprintln pe
    eprintln (tailLines releaseLog)

  -- Whole-project Lean environment audit across all shipped modules (every declaration, every axiom, statement binders)
  let resolvedWork ← IO.FS.realPath work
  let probeLean := resolvedWork / ".v1-prove-audit.lean"
  let probeJson := resolvedWork / ".v1-prove-audit.json"
  try IO.FS.removeFile probeJson catch _ => pure ()
  IO.FS.writeFile probeLean (mkProveAuditSource targets.buildModules probeJson frozenPairs)
  let auditLimit ← resolveStepTimeoutMs "env_audit" timeoutMs? stepTimeouts
  let aRes ← runProcTimed lake #["env", "lean", probeLean.toString] (some work) env (some auditLimit)
  let auditRes ← if !aRes.timedOut && aRes.exitCode == 0 then readUtf8File probeJson else pure (.error "")
  try IO.FS.removeFile probeLean catch _ => pure ()
  try IO.FS.removeFile probeJson catch _ => pure ()
  if let some fbe := frozenBindersErr? then
    factsErrs := factsErrs.push s!"L7 frozen binders error: {fbe}"
  if aRes.timedOut then
    timedOutSteps := timedOutSteps.push ("env_audit", "env audit exceeded time limit")
  else if aRes.exitCode != 0 then
    eprintln (tailLines (aRes.stdout ++ "\n" ++ aRes.stderr))
    factsErrs := factsErrs.push "env audit failed"
  else
    match auditRes with
    | .error e => factsErrs := factsErrs.push s!"env audit output missing: {e}"
    | .ok auditTxt =>
      match parseEnvAudit auditTxt with
      | .error e => factsErrs := factsErrs.push e
      | .ok audit =>
        for d in audit.sorryDecls do
          sorrySet := sorrySet.insert d
        if audit.reachedSorry && audit.sorryDecls.isEmpty then
          sorrySet := sorrySet.insert "sorryAx"
        let lockedNames := (lockData.axioms.map (·.1)).toList
        let declNames := (audit.declaredAxioms.map (·.1)).toList
        let (envExtra, envMissing) := diffAxioms lockedNames declNames
        for a in envExtra do extraAxSet := extraAxSet.insert a
        for a in audit.extraReachedAxioms do extraAxSet := extraAxSet.insert a
        for a in envMissing do missingAxSet := missingAxSet.insert a
        for (name, lType) in lockData.axioms do
          if let some (_, aType) := audit.declaredAxioms.find? (fun p => p.1 == name) then
            if aType != lType then
              mismatchSet := mismatchSet.insert name
        if actualCount == 0 then
          actualCount := audit.declaredAxioms.size
        -- R571 / R577 + Hole 1: compare every Book I entry's statement binder signature strictly via approved name
        if let some fb := frozenBinders? then
          let mut checkRefs := expectedBookIEntries
          for er in audit.bookIEntries do
            checkRefs := pushUnique checkRefs er
          for er in fb.order do
            checkRefs := pushUnique checkRefs er
          if checkRefs.isEmpty then
            factsErrs := factsErrs.push "unit:L7: no Book I entries found for binder freeze check"
          else
            for iss in validateFrozenBinders fb checkRefs audit.frozenStmtBinders factsNameByRef factsParsedOk do
              factsErrs := factsErrs.push s!"unit:L7:{iss.ref} ({iss.msg})"

  let sorryRefs := sortStrs sorrySet.toArray
  let extraAx := sortStrs extraAxSet.toArray
  let missingAx := sortStrs missingAxSet.toArray
  let typeMismatches := sortStrs mismatchSet.toArray
  if !typeMismatches.isEmpty then
    factsErrs := factsErrs.push s!"axiom type mismatches: {String.intercalate ", " typeMismatches.toList}"

  let mut problems : Array String := #[]
  if buildSorry || !sorryRefs.isEmpty then
    let sList := if sorryRefs.isEmpty then "sorry warning in build" else String.intercalate ", " sorryRefs.toList
    eprintln s!"sorry detected: {sList}"
    problems := problems.push s!"sorry ({sList})"
  if !extraAx.isEmpty then
    let ex := String.intercalate ", " extraAx.toList
    eprintln s!"extra axioms outside lock: {ex}"
    problems := problems.push s!"extra axioms [{ex}]"
  if !missingAx.isEmpty then
    let ms := String.intercalate ", " missingAx.toList
    eprintln s!"missing locked axioms: {ms}"
    problems := problems.push s!"missing axioms [{ms}]"
  if !factsErrs.isEmpty then
    for e in factsErrs do eprintln e
    problems := problems ++ factsErrs
  if !releaseTimedOut && !releaseOk then problems := problems.push "ReleaseI failed"
  if !factsTimedOut && !factsOk then problems := problems.push "Facts failed"

  -- Run fresh kernel check on the tree being judged (never cached across trees or runs);
  -- always runs before any PASS, and whenever an explicit leanchecker timeout override is set.
  let explicitLcTo ← hasExplicitStepTimeout "leanchecker" timeoutMs? stepTimeouts
  if (problems.isEmpty && timedOutSteps.isEmpty) || explicitLcTo then
    let kRes ← runKernelCheck lake leanchecker work env targets.checkerRoots timeoutMs? stepTimeouts
    let kFailed := kRes.failedRoots
    let kTimedOut := kRes.timedOutRoots
    if !kFailed.isEmpty then
      problems := problems.push s!"leanchecker failed ({String.intercalate ", " kFailed.toList})"
    if !kTimedOut.isEmpty then
      timedOutSteps := timedOutSteps.push ("leanchecker", s!"leanchecker exceeded time limit ({String.intercalate ", " kTimedOut.toList})")

  if !problems.isEmpty then
    let pDesc := String.intercalate "; " problems.toList
    if timedOutSteps.isEmpty then
      return (.fail, pDesc)
    else
      let toDesc := String.intercalate "; " (timedOutSteps.map (·.2)).toList
      return (.fail, s!"{pDesc}; unchecked: timeout ({toDesc})")
  else if !timedOutSteps.isEmpty then
    let firstStep := timedOutSteps[0]!.1
    let toDesc := String.intercalate "; " (timedOutSteps.map (·.2)).toList
    return (.timeout firstStep, s!"unchecked: timeout ({toDesc})")
  else
    return (.pass, s!"build + ReleaseI + Facts + envAudit + leanchecker ok; {actualCount}/{lockData.axioms.size} locked axioms; 0 sorry")

/-- Explicit CLI options for prove; no deadline is taken from the environment. -/
structure ProveCliArgs where
  tree : System.FilePath
  work? : Option System.FilePath := none
  binders? : Option System.FilePath := none
  inPlace : Bool := false
  stepTimeouts : StepTimeouts := {}

/-- A step limit is a natural number of milliseconds, including zero.
    Repeat the option for different steps; the last value for a repeated step wins. -/
def parseProveArgs (args : List String) : Except String ProveCliArgs := do
  let mut tree? : Option System.FilePath := none
  let mut work? : Option System.FilePath := none
  let mut binders? : Option System.FilePath := none
  let mut inPlace := false
  let mut stepTimeouts : StepTimeouts := {}
  let validSteps := #["build", "release_i", "facts", "env_audit", "leanchecker"]
  let mut rest := args
  while !rest.isEmpty do
    match rest with
    | "--work" :: d :: xs => work? := some d; rest := xs
    | "--binders" :: f :: xs => binders? := some f; rest := xs
    | "--in-place" :: xs => inPlace := true; rest := xs
    | "--step-timeout-ms" :: step :: raw :: xs =>
      if !validSteps.contains step then
        throw s!"unknown prove timeout step: {step}"
      let some ms := raw.toNat?
        | throw s!"--step-timeout-ms {step}: expected a natural number of milliseconds, got '{raw}'"
      stepTimeouts := stepTimeouts.insert step ms
      rest := xs
    | "--step-timeout-ms" :: _ =>
      throw "--step-timeout-ms requires STEP MS"
    | a :: xs =>
      if a.startsWith "-" || tree?.isSome then
        throw s!"unexpected argument: {a}"
      tree? := some a
      rest := xs
    | [] => break
  let some tree := tree?
    | throw ("usage: v1 prove TREE [--work DIR] [--binders FILE] [--in-place] " ++
        "[--step-timeout-ms STEP MS] (STEP: build, release_i, facts, env_audit, leanchecker)")
  return { tree, work?, binders?, inPlace, stepTimeouts }

def runProve (args : List String) : IO UInt32 := do
  let opts ← match parseProveArgs args with
    | .ok opts => pure opts
    | .error err => return ← printSummary "prove" .badInput err
  let (o, detail) ← proveTree opts.tree opts.work? opts.inPlace opts.binders? none opts.stepTimeouts
  printSummary "prove" o detail

end V1
