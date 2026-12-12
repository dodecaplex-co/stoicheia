import V1.Controls.E18
import V1.Controls.B08

namespace V1.Controls.A66
open V1 V1.Chain V1.Controls

/-! ## Core -/

def sourceSha : String := "e44fc1a995abc8c29957db3428b711e751580b28759a4415d8512f98e4c074e4"

def sourceClauses (src : String) : Except String (Array String) := do
  let mut out : Array String := #[]
  let mut current : Array String := #[]
  let mut next := 1
  for line in src.splitOn "\n" do
    if line.startsWith s!"{next}. " && next <= 7 then
      if !current.isEmpty then out := out.push (String.intercalate "\n" current.toList)
      current := #[String.ofList (line.toList.drop 3)]
      next := next + 1
    else if !current.isEmpty then
      if !line.isEmpty then current := current.push line
  if !current.isEmpty then out := out.push (String.intercalate "\n" current.toList)
  if next != 8 || out.size != 7 then throw "expected exactly seven numbered source clauses"
  return out

structure Pair where
  base : String
  changed : String
  units : Array String := #[]
  deriving Inhabited

structure Rule where
  n : Nat
  clause : String
  clauseSha : String
  implements : Array String
  keys : Array String
  reconciled : String
  voidPair : Pair
  reusePair : Pair
  deriving Inhabited

private def strings (v : Base.Value) : Except String (Array String) := do
  let some xs := valList? v | throw "expected string array"
  let some ss := xs.mapM valStr? | throw "non-string array member"
  if ss.any String.isEmpty || !B08.unique ss then throw "empty or duplicate string member"
  return ss

private def pair (v : Base.Value) (isVoid : Bool) : Except String Pair := do
  let some fields := valDict? v | throw "fixture pair is not a table"
  let expected := if isVoid then #["base", "changed", "units"] else #["base", "changed"]
  if fields.size != expected.size || fields.any (fun p => !expected.contains p.1) then throw "fixture pair fields"
  let base := (valFieldStr? v "base").getD ""
  let changed := (valFieldStr? v "changed").getD ""
  if !A76.canonicalRel base || !A76.canonicalRel changed ||
      !base.startsWith "testdata/reads/voiding/" || !changed.startsWith "testdata/reads/voiding/" then throw "fixture path outside trusted voiding fixtures"
  let units ← if isVoid then strings ((valField? v "units").getD .null) else pure #[]
  if isVoid && units.isEmpty then throw "a void fixture must name at least one affected subject"
  return { base, changed, units }

def parseRules (txt : String) : Except String (Array Rule) := do
  let doc ← (parseTomlStrict "reads/VOIDING.toml" txt).mapError (·.msg)
  let some fields := valDict? doc | throw "voiding table"
  if fields.size != 4 || fields.any (fun p => !#["schema", "version", "source_sha256", "rule"].contains p.1) ||
      valFieldStr? doc "schema" != some "stoicheia.voiding/1" || valFieldStr? doc "version" != some "1" ||
      valFieldStr? doc "source_sha256" != some sourceSha then throw "voiding schema/version/source pin"
  let some rows := valField? doc "rule" >>= valList? | throw "missing rule tables"
  if rows.size != 7 then throw "expected exactly seven rules"
  let mut out : Array Rule := #[]
  for row in rows do
    let some fs := valDict? row | throw "rule is not a table"
    if fs.size != 8 || fs.any (fun p => !#["n", "clause", "clause_sha256", "implements", "keys", "reconciled", "void", "reuse"].contains p.1) then throw "rule fields"
    let some (.int ni) := valField? row "n" | throw "rule number is not integral"
    let n := ni.toNat
    if ni < 1 || n > 7 || out.any (·.n == n) then throw "duplicate or invalid rule number"
    let some clause := valFieldStr? row "clause" | throw "missing clause"
    let some clauseSha := valFieldStr? row "clause_sha256" | throw "missing clause digest"
    let im ← strings ((valField? row "implements").getD .null)
    let keys ← strings ((valField? row "keys").getD .null)
    if keys.isEmpty || keys.any (fun k => !#["decl:", "stmt:", "axiom:", "file:", "facts:", "cited:", "heath:", "scan:", "rubric:gate", "book:", "sample:"].contains k) then throw "component kinds"
    let some reconciled := valFieldStr? row "reconciled" | throw "missing reconciliation"
    let vp ← pair ((valField? row "void").getD .null) true
    let rp ← pair ((valField? row "reuse").getD .null) false
    out := out.push { n, clause, clauseSha, implements := im, keys, reconciled, voidPair := vp, reusePair := rp }
  return out.qsort (fun a b => a.n < b.n)

/-- Import the installed checker's actual environment. No declaration whitelist and
    no path, source file or environment borrowed from the candidate's v1/. -/
def implementationEnvironment (root : System.FilePath) (timeoutMs? : Option Nat := none)
    (stepTimeouts : StepTimeouts := {}) : IO (Except String Lean.Environment) := do
  let lean ← resolveTool "lean"
  -- The PATH entry may be elan's proxy; its real path is not the toolchain root.
  let limit ← resolveStepTimeoutMs "env_audit" timeoutMs? stepTimeouts
  let rootQuery ← runProcTimed lean #["--print-prefix"] (some root) (← toolEnv) (some limit)
  if rootQuery.timedOut then return .error "timeout:env_audit"
  if rootQuery.exitCode != 0 then return .error "cannot resolve the installed Lean standard library"
  let sys := System.FilePath.mk (trimStr rootQuery.stdout)
  if !sys.isAbsolute || !(← isRegularFile (sys / "lib/lean/Init.olean")) then return .error "invalid Lean standard-library root"
  let previous ← Lean.searchPathRef.get
  try
    Lean.searchPathRef.set [root / ".lake/build/lib/lean", sys / "lib/lean"]
    return .ok (← Lean.importModules #[{module := `V1}] {})
  catch e => return .error e.toString
  finally Lean.searchPathRef.set previous

/-- The real computation used by admission; only setup is specific to a fixture. -/
def unitSets (tree work : System.FilePath) : IO (Except String (Std.HashMap String String)) := do
  let (facts, graph) ← match ← loadFactsAndGraph tree work with | .error e => return .error e | .ok p => pure p
  let gm ← match parseGraphMap graph with | .error e => return .error e | .ok g => pure g
  let units ← match ← loadBookIUnits tree false with | .error e => return .error e | .ok us => pure us
  if units.isEmpty then return .error "no fixture units"
  let some props := valField? facts "propositions" >>= valList? | return .error "fixture facts missing propositions"
  let mut refs : Std.HashMap String Base.Value := {}
  let mut names : Std.HashMap String String := {}
  for p in props do
    let some ref := valFieldStr? p "ref" | return .error "fixture ref missing"
    let some name := valFieldStr? p "name" | return .error "fixture name missing"
    if refs.contains ref then return .error "duplicate fixture ref"
    refs := refs.insert ref p
    names := names.insert ("Elements." ++ name) ref
  let inp ← match ← CoreIn.load tree {fixtureMode := true} with | .error e => return .error e | .ok i => pure i
  let h ← match ← E19.manifestHeath inp with | .error f => return .error f.msg | .ok h => pure h
  let norm ← match ← E19.readNormalization inp with | .error f => return .error f.msg | .ok es => pure es
  let gate ← match ← resolveGateRubric tree (some (tree / ".v1-inputs/evidence/reads/GATE.md")) true with | .error e => return .error e | .ok h => pure h
  let terms ← match ← readUtf8File (tree / "review/terms.toml") with
    | .error e => return .error e | .ok s => match parseTomlStr s with | .error e => return .error e | .ok t => pure t
  let overlaps ← parseOverlapRows tree
  let mut out : Std.HashMap String String := {}
  for u in units do
    let m ← match ← unitManifest tree u (units.foldl (fun n v => max n v.num) 0) refs names gm overlaps (some terms) h gate norm with
      | .error e => return .error e | .ok m => pure m
    if m.isEmpty || m.toArray.any (fun (_,v) => !isHexLower64 v) then return .error "unbound fixture component"
    out := out.insert u.short (Base.Sha256.digest (renderReadSet m).toUTF8)
  return .ok out

def fixtureInputs (tree : System.FilePath) : IO (Except String CoreIn) := CoreIn.load tree {fixtureMode := true}

def namedReadResult (n : Nat) (inp : CoreIn) : IO (Except String String) := do
  let out ← if n == 5 then E18.bookCore inp else B08.core inp
  if !out.timeouts.isEmpty then return .error ("timeout:" ++ out.timeouts[0]!.step)
  if out.findings.any (fun f => keyCause f.key |>.startsWith "input_") then return .error (reprStr out)
  return .ok (String.intercalate "\n" (sortStrs (out.findings.map (·.key))).toList)

def computed (n : Nat) (tree work : System.FilePath) : IO (Except String (Std.HashMap String String)) := do
  if n != 5 && n != 6 then return ← unitSets tree work
  let inp ← match ← fixtureInputs tree with | .error e => return .error e | .ok i => pure i
  let value ← match ← namedReadResult n inp with | .error e => return .error e | .ok s => pure s
  return .ok (({} : Std.HashMap String String).insert "book-I" value)

abbrev Admission := Nat → System.FilePath → System.FilePath → IO (Except String (Array String))

/-- With the base's captured read sets and gates retained in the changed fixture,
    use actual admission, including the whole-book and owner-sample routes. -/
def actualAdmission : Admission := fun n _ changed => do
  if n == 5 || n == 6 then
    let inp ← match ← fixtureInputs changed with | .error e => return .error e | .ok i => pure i
    let out ← if n == 5 then E18.bookCore inp else B08.core inp
    if !out.timeouts.isEmpty then return .error ("timeout:" ++ out.timeouts[0]!.step)
    if out.findings.any (fun f => keyCause f.key |>.startsWith "input_") then return .error (reprStr out)
    return .ok (if out.findings.isEmpty then #["book-I"] else #[])
  let inp ← match ← fixtureInputs changed with | .error e => return .error e | .ok i => pure i
  let result ← B08.withPrivateWork inp "A-66-admission" fun _ work => do
    let (outcome, detail) ← readsTree changed (changed / ".v1-inputs/evidence/reads")
      (some (changed / ".v1-inputs/evidence/reads/heath-1908.lock"))
      (some (changed / ".v1-inputs/evidence/reads/GATE.md")) (some work) true
    match outcome with
    | .pass => return .ok (inp.units.map (·.short))
    | .fail => return .ok #[]
    | .timeout step => return .error (inputMalformed "checker/admission" ("timeout:" ++ step))
    | _ => return .error (inputMalformed "checker/admission" detail)
  return result.mapError (·.msg)

private def ruleFinding (condition : String) (n : Nat) : Finding := E19.finding condition [s!"Rule{n}"]

def changedSubjects (old now : Std.HashMap String String) : Array String :=
  sortStrs ((old.toArray.map (·.1) ++ now.toArray.map (·.1)).foldl (fun acc s => if acc.contains s then acc else acc.push s) #[]
    |>.filter (fun u => old[u]? != now[u]?))

def admissionFindings (n : Nat) (changed admitted : Array String) : Array Finding :=
  if admitted.any changed.contains then #[ruleFinding "admission_bypass" n] else #[]

structure Facts where
  deriving Inhabited

def core (inp : CoreIn) (_f : Facts) (admit : Admission := actualAdmission) : IO CoreOut := do
  let result ← B08.withPrivateWork inp "A-66" fun root work => do
    let src ← match ← A76.readText root "reads/SPEC-8.md" "reads/SPEC-8.md" with
      | .error _ => return .ok (CoreOut.ofFindings #[E19.finding "unavailable" ["source"]]) | .ok s => pure s
    if Base.Sha256.digest src.toUTF8 != sourceSha then return .ok (CoreOut.ofFindings #[E19.finding "unavailable" ["source"]])
    let clauses ← match sourceClauses src with
      | .error _ => return .ok (CoreOut.ofFindings #[E19.finding "unavailable" ["source"]]) | .ok cs => pure cs
    let override := inp.fixtureMode && (← isRegularFile (inp.evidence?.getD (inp.tree / "missing") / "checker-voiding/VOIDING.toml"))
    let txt ← if override then
        match ← readEvidence inp "checker-voiding/VOIDING.toml" with | .error f => return .error f | .ok s => pure s
      else match ← A76.readText root "reads/VOIDING.toml" "reads/VOIDING.toml" with | .error f => return .error f | .ok s => pure s
    if (trimStr txt).isEmpty then
      return .error (inputEmpty (if override then "evidence/checker-voiding/VOIDING.toml" else "reads/VOIDING.toml") "empty voiding table")
    let rules ← match parseRules txt with
      | .error e => return .ok (CoreOut.ofFindings #[{key := "malformed:reads/VOIDING.toml", msg := e}]) | .ok rs => pure rs
    let env ← match ← implementationEnvironment root inp.timeoutMs? inp.stepTimeouts with
      | .error e => return .error (inputUnreadable "checker/environment" e) | .ok e => pure e
    let mut fs := #[]
    for rule in rules do
      if rule.clause != clauses[rule.n-1]! || Base.Sha256.digest rule.clause.toUTF8 != rule.clauseSha then fs := fs.push (ruleFinding "unbound" rule.n)
      if rule.implements.isEmpty || rule.implements.any (fun name => !env.contains name.toName) then fs := fs.push (ruleFinding "unimplemented" rule.n)
      if (trimStr rule.reconciled).isEmpty then fs := fs.push (ruleFinding "unreconciled" rule.n)
    if !fs.isEmpty then return .ok (CoreOut.ofFindings fs)
    for rule in rules do
      for (pair, isVoid) in #[(rule.voidPair,true), (rule.reusePair,false)] do
        if !(← isPathDir (root / pair.base)) || !(← isPathDir (root / pair.changed)) then
          return .ok (CoreOut.ofFindings #[ruleFinding "fixture_absent" rule.n])
        let old ← match ← computed rule.n (root / pair.base) (work / s!"rule{rule.n}/base") with
          | .error e => return .error (inputMalformed pair.base e) | .ok s => pure s
        let now ← match ← computed rule.n (root / pair.changed) (work / s!"rule{rule.n}/changed") with
          | .error e => return .error (inputMalformed pair.changed e) | .ok s => pure s
        let changed := changedSubjects old now
        if changed != sortStrs (if isVoid then pair.units else #[]) then
          return .ok (CoreOut.ofFindings #[ruleFinding (if isVoid then "void_misclassified" else "reuse_misclassified") rule.n])
        let baseAdmitted ← match ← admit rule.n (root / pair.base) (root / pair.base) with
          | .error e => return .error (inputMalformed pair.base e) | .ok us => pure us
        if old.toArray.any (fun (u,_) => !baseAdmitted.contains u) then
          return .ok (CoreOut.ofFindings #[ruleFinding "baseline_not_clear" rule.n])
        if isVoid then
          let admitted ← match ← admit rule.n (root / pair.base) (root / pair.changed) with
            | .error e => return .error (inputMalformed pair.changed e) | .ok us => pure us
          let bypass := admissionFindings rule.n changed admitted
          if !bypass.isEmpty then return .ok (CoreOut.ofFindings bypass)
    return .ok ({} : CoreOut)
  match result with
  | .ok out => return out
  | .error f =>
    if f.msg.startsWith "timeout:" then return CoreOut.ofTimeout ((f.msg.splitOn ":")[1]?.getD "build") f.msg
    return CoreOut.ofFindings #[f]

def control : Control := {
  id := "A-66", family := "read", scope := "book"
  control := "Seven source-bound voiding rules exercise actual computation and admission"
  redWhen := "unbound or unresolved rule, misclassified fixture, or admission bypass"
  upstream := "installed checker source, voiding metadata and trusted fixtures", release := "v1"
  edges := #[{ id := "reads_voiding", fromPats := #["checker"], toPat := "book:I", check := "reads_voiding", status := .built, order := 1640 }]
  routes := #[{ check := "reads_voiding", clean := "testdata/chain/A-66/clean", plant := "testdata/chain/A-66/bad-voiding-unimplemented", target := "book:I", key := "unimplemented:Rule5" }]
  plants := #[
    {check := "reads_voiding", fixture := "testdata/chain/A-66/bad-voiding-rule1", target := "book:I", key := "reuse_misclassified:Rule1"},
    {check := "reads_voiding", fixture := "testdata/chain/A-66/bad-voiding-clause", target := "book:I", key := "unbound:Rule4"}
    , {check := "reads_voiding", fixture := "testdata/chain/A-66/bad-voiding-name", target := "book:I", key := "unimplemented:Rule5"}
    , {check := "reads_voiding", fixture := "testdata/chain/A-66/bad-voiding-reordered", target := "book:I", key := "unimplemented:Rule5"}
    , {check := "reads_voiding", fixture := "testdata/chain/A-66/bad-voiding-empty", target := "book:I", key := "input_empty:evidence/checker-voiding/VOIDING.toml"}
  ]
  inputs := #["installed checker reads/SPEC-8.md", "installed checker reads/VOIDING.toml", "installed checker testdata/reads/voiding/"]
  causes := #["unavailable", "malformed", "unbound", "unimplemented", "unreconciled", "fixture_absent", "void_misclassified", "reuse_misclassified", "admission_bypass", "baseline_not_clear"]
}
end V1.Controls.A66

/-! ## Adapter -/
namespace V1.Controls.A66

def facts (_ctx : V1.Chain.ChainCtx) : Facts := {}

def checks : Array (String × V1.Chain.EdgeCheckFn) :=
  #[("reads_voiding", leanGlobalAdapter (fun inp f => core inp f) facts)]

end V1.Controls.A66
