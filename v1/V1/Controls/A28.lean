import V1.Controls.Core
import V1.Controls.Shared.BuildInputs
import V1.Controls.Adapt
import V1.Controls.Shared.TreeInputs

namespace V1.Controls.A28
open V1 V1.Chain V1.Controls

/-! ## Core -/

-- TWIN of A23.lean, A41.lean `safeKeys` (ADAPT E-d; MERGE-RULES M6: one shared place at the next interface change).
/-- A backstop: re-anchor only an offending segment (`hashAnchor`), never the whole key. -/
private def safeKeys (o : CoreOut) : CoreOut :=
  { o with findings := o.findings.map fun f =>
      if (keyLint f.key).isNone then f else
        match f.key.splitOn ":" with
        | cause :: anchors =>
          let fixA := fun (a : String) => if (anchorForm? a).isSome then a else hashAnchor a
          { key := mkKey (if isCauseName cause then cause else "input_malformed") (anchors.map fixA)
            msg := f.msg ++ s!" (anchor {f.key})" }
        | [] => f }

/-- A Lean name as one key anchor: itself when it has an anchor form, else `hashAnchor` of the whole name (a name
    may hold `:` inside guillemets; it is hashed before the key is joined, ADAPT E-d). -/
private def nameAnchor (n : String) : String := if n.contains ':' || (anchorForm? n).isNone then hashAnchor n else n

-- TWIN of A23.lean, A28.lean, A38.lean `stageCopy` (review-b1 X-1; MERGE-RULES M6: `Shared/Work.lean` at the next
-- interface change). The judged tree's folders and regular files, never its build products (`.lake`) or repository
-- (`.git`), copied into a private folder outside it; a symlink or special file is not copied (the build then fails
-- closed). Nothing is written under the judged tree.
private partial def stageCopy (src dst : System.FilePath) (top : Bool := true) : IO Unit := do
  IO.FS.createDirAll dst
  for e in ← src.readDir do
    if top && (e.fileName == ".lake" || e.fileName == ".git") then continue
    let md ← e.path.symlinkMetadata
    match md.type with
    | .dir => stageCopy e.path (dst / e.fileName) false
    | .file => IO.FS.writeBinFile (dst / e.fileName) (← IO.FS.readBinFile e.path)
    | _ => pure ()

structure DirectUser where
  name : String
  moduleName : String
  auxiliary : Bool
  users : Array String
  deriving Inhabited
structure Facts where
  walked : Nat
  axiomDeclared : Bool
  direct : Array DirectUser
  deriving Inhabited
private def expected := #["Elements.BookI.Prop4", "Elements.BookI.Prop8"]
private def parentOf (n : String) := expected.find? (fun p => n.startsWith (p ++ "."))

/-- Decide from direct Expr edges, never from transitive axiom reachability. -/
def judge (facts : Facts) (locked : Bool) : CoreOut := Id.run do
  let mut fs := #[]
  if facts.walked == 0 then fs := fs.push { key := "probe_empty", msg := "zero Elements constants walked" }
  if !locked || !facts.axiomDeclared then
    fs := fs.push { key := "axiom_absent:Elements.Tacit.superposition", msg := "superposition must be a declared, locked axiom" }
  for d in facts.direct do
    if !expected.contains d.name && !(d.auxiliary && (parentOf d.name).isSome) then
      fs := fs.push { key := mkKey "direct_use" [nameAnchor d.name], msg := s!"{d.name} ({d.moduleName}) directly names superposition" }
    else if d.auxiliary then
      let p := (parentOf d.name).getD ""
      for user in d.users do
        if user != p && !(user.startsWith (p ++ ".") && facts.direct.any (fun x => x.name == user && x.auxiliary)) then
          fs := fs.push { key := mkKey "aux_escape" [nameAnchor d.name], msg := s!"{d.name} escapes its parent through {user}" }
  for p in expected do
    if !facts.direct.any (·.name == p) then
      fs := fs.push { key := mkKey "expected_user_missing" [nameAnchor p], msg := s!"{p} does not directly name superposition" }
  return safeKeys (.ofFindings fs)

private def probeBody : String := r###"
open Lean
set_option maxRecDepth 8192
set_option maxHeartbeats 0
run_cmd do
  let env ← getEnv
  let target := `Elements.Tacit.superposition
  let mut walked := 0
  let mut direct : Array (Name × Name × Bool) := #[]
  let mut rev : Std.HashMap Name (Array String) := {}
  let nMods := env.header.moduleNames.size
  let mut usesAx := Array.replicate nMods false
  if let some axIdx := env.getModuleIdxFor? target then
    if axIdx.toNat < nMods then usesAx := usesAx.set! axIdx.toNat true
  for _ in [:nMods] do
    let mut changed := false
    for i in [:nMods] do
      if !usesAx[i]! && i < env.header.moduleData.size then
        let imps := env.header.moduleData[i]!.imports
        if imps.any (fun imp => (env.getModuleIdx? imp.module).any (fun j => j.toNat < nMods && usesAx[j.toNat]!)) then
          usesAx := usesAx.set! i true
          changed := true
    if !changed then break
  for (n, ci) in env.constants.toList do
    let some idx := env.getModuleIdxFor? n | continue
    let mod := env.header.moduleNames[idx.toNat]!
    let inElements := (`Elements).isPrefixOf mod
    let inScope := inElements || (idx.toNat < nMods && usesAx[idx.toNat]!)
    if !inScope then continue
    if inElements then walked := walked + 1
    let deps := ci.type.getUsedConstants ++ ((ci.value? (allowOpaque := true)).map Expr.getUsedConstants).getD #[]
    for dep in deps do rev := rev.insert dep ((rev.getD dep #[]).push n.toString)
    if deps.contains target then
      let mut aux := false
      for p in [`Elements.BookI.Prop4, `Elements.BookI.Prop8] do
        if p.isPrefixOf n && n != p then
          let tail := n.toString.splitOn "." |>.getLast!
          let internal := tail.startsWith "_" ||
            (tail.startsWith "match_" && (tail.drop 6).toString.toNat?.isSome) ||
            (tail.startsWith "proof_" && (tail.drop 6).toString.toNat?.isSome)
          if internal && (env.getModuleIdxFor? p).any (fun pi => pi.toNat == idx.toNat) then
            let dr ← findDeclarationRanges? n
            let pr ← findDeclarationRanges? p
            aux := dr.isNone || (dr.map (fun r => (r.range.pos, r.range.endPos))) == (pr.map (fun r => (r.range.pos, r.range.endPos)))
      direct := direct.push (n, mod, aux)
  let rows := direct.map fun (n, m, a) => Json.mkObj [
    ("name", Json.str n.toString), ("module", Json.str m.toString), ("aux", Json.bool a),
    ("users", Json.arr ((rev.getD n #[]).map Json.str))]
  let ax := match env.find? target with | some (.axiomInfo _) => true | _ => false
  IO.println ("V1-A28\t" ++ (Json.mkObj [("walked", toJson walked), ("axiom", Json.bool ax), ("direct", Json.arr rows)]).compress)
"###

private def parseFacts (s : String) : Except String Facts := do
  let d ← parseJsonStr s
  let some walked := valField? d "walked" >>= (fun v => v.integer?.map Int.toNat) | throw "missing walked count"
  let some (.bool axiomDeclared) := valField? d "axiom" | throw "missing axiom flag"
  let some ds := valField? d "direct" >>= valList? | throw "missing direct users"
  let direct ← ds.mapM fun row => do
    let some name := valFieldStr? row "name" | throw "missing name"
    let some moduleName := valFieldStr? row "module" | throw "missing module"
    let some (.bool auxiliary) := valField? row "aux" | throw "missing auxiliary flag"
    let some us := valField? row "users" >>= valList? | throw "missing reverse edges"
    let users ← us.mapM fun v => match valStr? v with | some s => pure s | none => throw "nonstring reverse user"
    return { name, moduleName, auxiliary, users : DirectUser }
  return { walked, axiomDeclared, direct }

/-- Collect the direct-edge table absent from the frozen E1 probe. Each step is bounded. -/
private def run (inp : CoreIn) : IO CoreOut := do
  let lockRel := "Certificate/axioms.lock"
  let lock ← match ← inp.readDeclared lockRel with
    | .ok s => pure s | .error f => return .ofFindings #[f]
  if (trimStr lock).isEmpty then return .ofFindings #[inputEmpty lockRel "empty lock"]
  let ld ← match parseTomlStr lock with
    | .ok d => pure d | .error e => return .ofFindings #[inputMalformed lockRel e]
  let some axs := valField? ld "axioms" >>= valDict?
    | return .ofFindings #[inputMalformed lockRel "missing [axioms]"]
  if axs.isEmpty then return .ofFindings #[inputEmpty lockRel "empty [axioms]"]
  if axs.any (fun (_, v) => (valStr? v).all (fun s => (trimStr s).isEmpty)) then
    return .ofFindings #[inputMalformed lockRel "axiom statements must be nonempty strings"]
  let locked := axs.any fun (k, v) => (k == "Tacit.superposition" || k == "Elements.Tacit.superposition") && (valStr? v).isSome
  if !(← isPathDir (inp.tree / "Elements")) then return .ofFindings #[inputMissing "Elements" "missing Elements tree"]
  let rels := (← walkRegularFiles (inp.tree / "Elements")).filter (·.endsWith ".lean")
  if rels.isEmpty then return .ofFindings #[inputEmpty "Elements" "zero Lean source files"]
  let mut modules := #[]
  for rel in #["Elements.lean"] ++ inp.units.map (fun u => s!"Elements/BookI/Prop{pad2 u.num}.lean") do
    match ← inp.readDeclared rel with
    | .error f => return .ofFindings #[f]
    | .ok s => if (trimStr s).isEmpty then return .ofFindings #[inputEmpty rel "empty Lean source"]
  modules := modules.push "Elements"
  for rel in rels do
    let full := "Elements/" ++ rel
    match ← inp.readDeclared full with
    | .error f => return .ofFindings #[f]
    | .ok s => if (trimStr s).isEmpty then return .ofFindings #[inputEmpty full "empty Lean source"]
    modules := modules.push ((full.dropEnd 5).toString.replace "/" ".")
  for rel in #["lakefile.toml", "lean-toolchain"] do
    match ← inp.readDeclared rel with
    | .error f => return .ofFindings #[f]
    | .ok s => if (trimStr s).isEmpty then return .ofFindings #[inputEmpty rel "empty build input"]
  -- review-b1 X-1 (ADAPT A-28 item 2), until the tier-lean step lands: build in a private copy outside the judged
  -- tree, removed afterwards; nothing is written under `inp.tree`.
  if let .error f ← Shared.validateBuildInputs inp.tree then return .ofFindings #[f]
  IO.FS.withTempDir fun stage => do
    stageCopy inp.tree stage
    let work := stage / ".v1-work/A28"
    IO.FS.createDirAll work
    IO.FS.writeFile (work / "Probe.lean") (String.intercalate "\n" (modules.toList.map ("import " ++ ·)) ++ "\nimport Lean\n" ++ probeBody)
    for (step, args) in #[("a28_build", #["build"] ++ modules), ("env_audit", #["env", "lean", ".v1-work/A28/Probe.lean"])] do
      let limit ← resolveStepTimeoutMs step inp.timeoutMs? inp.stepTimeouts
      let r ← runProcTimed "lake" args (some stage) (timeoutMs? := some limit)
      if r.timedOut then return .ofTimeout step "environment collection exceeded limit"
      if r.exitCode != 0 then return .ofFindings #[{ key := "probe_unavailable", msg := s!"{step}: exit {r.exitCode}: {clipStr (r.stderr ++ r.stdout) 250}" }]
      if step == "env_audit" then
        let lines := (r.stdout.splitOn "\n").filter (·.startsWith "V1-A28\t")
        if lines.length != 1 then return .ofFindings #[inputMalformed "env_audit" "expected exactly one direct-edge table"]
        match parseFacts ((lines[0]!.drop 7).toString) with
        | .error e => return .ofFindings #[inputMalformed "env_audit" e]
        | .ok f => return judge f locked
    return .ofFindings #[{ key := "probe_unavailable", msg := "probe did not run" }]

def core (inp : CoreIn) : IO CoreOut := Shared.withTreeInputs inp do
  try return safeKeys (← run inp)
  catch e => return .ofFindings #[inputUnreadable "env_audit" s!"cannot collect environment input: {e}"]

def control : Control := {
  id := "A-28", family := "edition", scope := "book", control := "Only I.4 and I.8 directly use superposition"
  redWhen := "direct use outside exact parent and compiler auxiliary set", upstream := "all Elements Lean and lock", release := "all"
  note := "Bounded local Lean probe supplies the direct edges absent from E1"
  edges := #[{ id := "superposition_scope", check := "superposition_scope", fromPats := #["foundations", "companions", "proof:u"], toPat := "book:I", status := .built, order := 310 }]
  routes := #[{ check := "superposition_scope", clean := "testdata/chain/A-28/clean", plant := "testdata/chain/A-28/plant-helper", target := "book:I", key := "direct_use:Elements.Figure.lay" }]
  plants := #[
    { check := "superposition_scope", fixture := "testdata/chain/A-28/plant-workspace-file", target := "book:I", key := "input_unreadable:env_audit" },
    { check := "superposition_scope", fixture := "testdata/chain/A-28/plant-quoted-name", target := "book:I", key := "direct_use:h9a8033d6514e" },
    { check := "superposition_scope", fixture := "testdata/chain/A-28/plant-root-use", target := "book:I", key := "direct_use:Elements.rootBypass" },
    { check := "superposition_scope", fixture := "testdata/chain/A-28/plant-root-missing", target := "book:I", key := "input_missing:Elements.lean" },
    { check := "superposition_scope", fixture := "testdata/chain/A-28/plant-proof-missing", target := "book:I", key := "input_missing:Elements/BookI/Prop04.lean" },
    { check := "superposition_scope", fixture := "testdata/chain/A-28/plant-lakefile-missing", target := "book:I", key := "input_missing:lakefile.toml" },
    { check := "superposition_scope", fixture := "testdata/chain/A-28/plant-toolchain-missing", target := "book:I", key := "input_missing:lean-toolchain" },
    { check := "superposition_scope", fixture := "testdata/chain/A-28/plant-internal-user", target := "book:I", key := "direct_use:Elements.BookI.Prop4._lay" },
    { check := "superposition_scope", fixture := "testdata/chain/A-28/plant-type-use", target := "book:I", key := "direct_use:Elements.Figure.typeUse" },
    { check := "superposition_scope", fixture := "testdata/chain/A-28/plant-direct", target := "book:I", key := "direct_use:Elements.BookI.Prop5" },
    { check := "superposition_scope", fixture := "testdata/chain/A-28/plant-inmodule", target := "book:I", key := "direct_use:Elements.BookI.Prop4.lay" },
    { check := "superposition_scope", fixture := "testdata/chain/A-28/plant-expected", target := "book:I", key := "expected_user_missing:Elements.BookI.Prop4" },
    { check := "superposition_scope", fixture := "testdata/chain/A-28/plant-lock-missing", target := "book:I", key := "input_missing:Certificate/axioms.lock" },
    { check := "superposition_scope", fixture := "testdata/chain/A-28/plant-elements-missing", target := "book:I", key := "input_missing:Elements" },
    { check := "superposition_scope", fixture := "testdata/chain/A-28/plant-unreadable", target := "book:I", key := "input_unreadable:Certificate/axioms.lock" },
    { check := "superposition_scope", fixture := "testdata/chain/A-28/plant-malformed", target := "book:I", key := "input_malformed:Certificate/axioms.lock" },
    { check := "superposition_scope", fixture := "testdata/chain/A-28/plant-empty", target := "book:I", key := "input_empty:Certificate/axioms.lock" }]
  inputs := #["lakefile.lean", "lake-manifest.json", "Elements.lean", "Elements/BookI/PropNN.lean", "Elements/**/*.lean", "Certificate/axioms.lock", "lakefile.toml", "lean-toolchain"]
  causes := #["direct_use", "expected_user_missing", "aux_escape", "axiom_absent", "probe_empty", "probe_unavailable"]
  cores := #[("superposition_scope", .global core)]
}
end V1.Controls.A28

/-! ## Adapter -/
