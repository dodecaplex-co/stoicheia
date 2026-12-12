import V1.Controls.Core
import V1.Views.Render

namespace V1.Controls.Shared.Views
open V1 V1.Chain V1.Controls

def checked (root : System.FilePath) (rel : String) : IO (Except Finding String) := do
  let p := root / rel
  try
    let m ← p.symlinkMetadata
    if m.type != .file then return .error (inputUnreadable rel "expected a regular file")
  catch e =>
    match e with
    | .noFileOrDirectory .. => return .error (inputMissing rel "required input absent")
    | _ => return .error (inputUnreadable rel "cannot inspect input")
  match ← readUtf8File p with
  | .error _ => return .error (inputUnreadable rel "cannot read UTF-8 input")
  | .ok s =>
    if (trimStr s).isEmpty then return .error (inputEmpty rel "empty input")
    return .ok s

def allowed (id rel : String) : Bool :=
  !rel.isEmpty && !(System.FilePath.mk rel).isAbsolute && !(rel.splitOn "/").contains ".." &&
  (#["units/units.json", "facts.json", "review/terms.toml", "docs/reports/overlaps.md", "Elements", "Elements/"].contains rel ||
   rel.startsWith "heath/I/" || rel.startsWith "review/I/" || rel.startsWith "Elements/" ||
   rel.startsWith "docs/reports/gaps-book-" ||
   (id == "index" && rel == "mishnah/intro/I.md") ||
   -- gofaster8 counts: the texts that hold count markers, and the lock the axiom counts come from
   (id == "counts" && (V1.Views.countFiles.contains rel || rel == "Certificate/axioms.lock")) ||
   (id == "E13" && (rel.startsWith "figures/I" || rel.startsWith "mishnah/I/" || rel.startsWith "reading/I/")) ||
   ((id == "X03" || id == "X04") && (rel.startsWith "heath/II/" || rel.startsWith "heath/III/" || rel.startsWith "review/II/" || rel.startsWith "review/III/")))

def snapshot (root : System.FilePath) (rels : Array String) : IO String := do
  let mut out := ""
  for rel in sortStrs rels do
    let p := root / rel
    if ← isPathDir p then
      let names := sortStrs ((← p.readDir).map (·.fileName))
      out := out ++ rel ++ "\tdirectory\t" ++ String.intercalate "," names.toList ++ "\n"
    else if ← isRegularFile p then
      out := out ++ rel ++ "\tsha256\t" ++ Base.Sha256.digest (← IO.FS.readBinFile p) ++ "\n"
    else out := out ++ rel ++ "\tabsent\n"
  return out

/-- Snapshot only declared renderer inputs and their directory inventories.
    The target view is included for race detection; other committed views are
    never read to decide this view. -/
def declaredViewInputs (inp : CoreIn) (id : String) (n : Nat) : IO (Except Finding (Array String)) := do
  -- gofaster8 counts: the count files, the lock, the overlap catalogue and Book I's facts, Heath and records
  if id == "counts" then
    let mut rels := #["units/units.json", "facts.json", "review/terms.toml", "docs/reports/overlaps.md",
      "Certificate/axioms.lock"] ++ V1.Views.countFiles
    for num in (Array.range 48).map (· + 1) do
      rels := rels ++ #[s!"heath/I/{pad2 num}.md", s!"review/I/{pad2 num}.toml"]
    let leaves := rels
    for rel in leaves do
      let mut p := (System.FilePath.mk rel).parent
      while let some dir := p do
        if dir.toString.isEmpty || dir.toString == "." then break
        if !rels.contains dir.toString then rels := rels.push dir.toString
        p := dir.parent
    return .ok rels
  let mut rels := #["units/units.json", "facts.json"]
  if id == "index" then rels := rels ++ #["book/I/index.md", "book/I/front.md", "heath/I/front.md", "mishnah/intro/I.md"]
  else rels := rels.push (if id == "E13" then s!"book/I/{pad2 n}.md" else if id == "X03" then "CERTIFICATE.md" else "GRAPH.md")
  if id != "X04" then
    rels := rels ++ #["review/terms.toml", "docs/reports/gaps-book-I.md"]
    if id != "index" then rels := rels.push "docs/reports/overlaps.md"
  let nums := if id == "E13" then #[n] else (Array.range 48).map (· + 1)
  for num in nums do
    rels := rels.push s!"heath/I/{pad2 num}.md"
    if id != "X04" then rels := rels.push s!"review/I/{pad2 num}.toml"
  if id == "E13" then rels := rels ++ #[s!"mishnah/I/{pad2 n}.md", s!"reading/I/{pad2 n}.md", "figures/I"]
  if id == "X03" then rels := rels ++ #["lakefile.toml", "lean-toolchain", "lake-manifest.json"]
  let entries ← if id == "index" then pure #[] else
    walkTreeEntries inp.tree [".git", ".lake", ".v1-work", ".v1-inputs", "v1", ".control-work", ".test-work"]
  for (rel,kind) in entries do
    let source := (id == "E13" && rel.startsWith "Elements/") ||
      (id == "X03" && (rel.endsWith ".lean" || #["Elements", "Audit", "Certificate", "Staging"].any (fun p => rel == p || rel.startsWith (p ++ "/"))))
    let figure := id == "E13" && (rel == s!"figures/I/{pad2 n}.svg" || (rel.startsWith s!"figures/I/{pad2 n}-" && rel.endsWith ".svg"))
    if source || figure then
      if kind != .file then return .error (inputUnreadable rel "non-regular declared source input")
      if rel.endsWith ".lean" || figure then rels := rels.push rel
  -- Parents record additions/removals; absent optional files remain explicit.
  let leaves := rels
  for rel in leaves do
    let mut p := (System.FilePath.mk rel).parent
    while let some dir := p do
      if dir.toString.isEmpty || dir.toString == "." then break
      if !rels.contains dir.toString then rels := rels.push dir.toString
      p := dir.parent
  return .ok rels

def viewState (inp : CoreIn) (id : String) (n : Nat) : IO (Except Finding String) := do
  match ← declaredViewInputs inp id n with
  | .error f => return .error f
  | .ok rels => return .ok (← snapshot inp.tree rels)

def preflight (inp : CoreIn) : IO (Except Finding Unit) := do
  let txt ← match ← checked inp.tree "facts.json" with
    | .ok t => pure t
    | .error f => return .error f
  match parseJsonStr txt with
  | .error _ => return .error (inputMalformed "facts.json" "malformed JSON")
  | .ok _ => return .ok ()
/-- The caller's release selects the publication scope, never the unit manifest. -/
def releaseScope (inp : CoreIn) : IO (Except Finding Unit) := do
 if inp.release != "v1" then return .error (inputMalformed "--release" "this checker publishes v1 (Book I) only")
 return .ok ()

def mapError (e : V1.Views.Cause) : Finding :=
 let path := e.anchor
 let cause := if e.condition == "used-here-mismatch" then "used_here_mismatch"
   else if e.condition == "missing" && !(containsSub path ".json." || containsSub path ".toml.") then "input_missing"
   else if #["unreadable", "invalid-utf8", "symlink"].contains e.condition then "input_unreadable"
   else if e.condition == "empty" then "input_empty" else "input_malformed"
 {key := cause ++ ":" ++ path, msg := e.message}

/-- Fresh facts do not excuse malformed declared facts. Check the caller-index
    fields before X03 stages and builds the judged tree's own sources. -/
def sharedInput (inp : CoreIn) : IO (Except CoreOut Unit) := do
 let action : V1.Views.M Unit := do
  let doc ← V1.Views.loadJson "facts.json"
  V1.Views.validateReleaseFields doc #["I"]
  V1.Views.validateFacts (V1.Views.releaseDocument doc #["I"]) #["I"] true
 let (result,_) ← action.run.run {root := inp.tree}
 return match result with
  | .ok _ => .ok ()
  | .error es => .error (.ofFindings (es.map mapError))

/-- A-44 pins attribution independently of the byte comparator. The optional
    constant parameter permits a source-constant mutation to be judged in Lean. -/
def attributionFindings (path generated committed : String)
    (constant : String := V1.Views.pageAttributionLine) : Array Finding := Id.run do
 let phrase := "Generated by the page generator"
 let approved := "<!-- " ++ phrase ++ ". Do not edit by hand. -->"
 let mut fs : Array Finding := #[]
 if constant != approved then fs := fs.push {key := "attribution_wrong:constant", msg := "page attribution constant differs from the approved line"}
 if (generated.splitOn "\n").headD "" != approved then fs := fs.push {key := "attribution_wrong:generator", msg := "generator attribution differs from the approved line"}
 let first := (committed.splitOn "\n").headD ""
 if first != approved then
  let cause := if containsSub first phrase then "attribution_altered" else "attribution_absent"
  fs := fs.push {key := cause ++ ":" ++ path, msg := "line 1 must carry the exact page attribution"}
 if (committed.splitOn "\n").any (fun line => containsSub line "Generated by " && line != approved) then
  fs := fs.push {key := "other_attribution:" ++ path, msg := "page names another generator"}
 return fs

/-- A bounded native action has no subprocess, driver, receipt or mutable tool source. -/
def bounded {α : Type} (limit : Nat) (action : IO α) : IO (Option α) := do
 let task ← IO.asTask action Task.Priority.dedicated
 let mut remaining := limit
 repeat
  if ← IO.hasFinished task then
   match ← IO.wait task with
   | .ok value => return some value
   | .error e => throw e
  if remaining == 0 then
   IO.cancel task
   return none
  let tick := min 10 remaining
  IO.sleep tick.toUInt32
  remaining := remaining - tick

/-- All three controls call the same compiled views, with the same typed errors
    and allowed read lists as the former receipts. -/
def render (inp : CoreIn) (id : String) (num : Nat) (tree : System.FilePath)
    (committed : Option String := none) : IO (Except CoreOut String) := do
 -- I1 step 33: exit-on-panic is set by the v1 and views-test mains, not here (see V1/Render.lean)
 if let .error f ← releaseScope inp then return .error (.ofFindings #[f])
 let action : V1.Views.M String := do
  if id == "E13" then
   let i ← V1.Views.loadInputs (some num) false #["I"]
   let expected ← V1.Views.page num i
   if let some actual := committed then
    if !V1.Views.usedHereMatches (V1.Views.jf i.facts s!"I.{num}") actual then
     V1.Views.badAt s!"book/I/{pad2 num}.md" "used-here-mismatch" "committed used-here marks disagree with own_axioms"
   return expected
  else if id == "X03" then V1.Views.certificate (← V1.Views.loadInputs none false #["I"] true)
  else if id == "X04" then V1.Views.graph (← V1.Views.loadInputs none true #["I"] true)
  else V1.Views.badAt "generator" "invalid" "unknown renderer"
 let step := "render_" ++ id.toLower
 let limit ← resolveStepTimeoutMs step inp.timeoutMs? inp.stepTimeouts
 let some (result,state) ← bounded limit (action.run.run {root := tree})
   | return .error (.ofTimeout step "native generator timed out")
 match result with
 | .error es => return .error (.ofFindings (es.map mapError))
 | .ok expected =>
  if expected.isEmpty then return .error (.ofFindings #[{key := "generator_empty", msg := "native generator produced empty output"}])
  let deps := state.deps
  if deps.isEmpty || !deps.contains "facts.json" || !deps.contains "units/units.json" then
   return .error (.ofFindings #[{key := "generator_failed", msg := "incomplete dependency receipt"}])
  for p in deps do
   if !allowed id p then return .error (.ofFindings #[{key := "input_unwired:" ++ p, msg := "generator read an undeclared path"}])
  return .ok expected

def renderIndex (inp : CoreIn) : IO (Except CoreOut (Array (String × String))) := do
 if let .error f ← releaseScope inp then return .error (.ofFindings #[f])
 let limit ← resolveStepTimeoutMs "render_e13" inp.timeoutMs? inp.stepTimeouts
 let some (result,state) ← bounded limit (V1.Views.indexOutputs.run.run {root := inp.tree})
   | return .error (.ofTimeout "render_e13" "native index generator timed out")
 match result with
 | .error es => return .error (.ofFindings (es.map mapError))
 | .ok outputs =>
  if outputs.size != 2 || outputs.any (fun (_,text) => text.isEmpty) then
   return .error (.ofFindings #[{key := "generator_empty", msg := "index generator must return both views"}])
  for p in state.deps do
   if !allowed "index" p then return .error (.ofFindings #[{key := "input_unwired:" ++ p, msg := "index generator read an undeclared path"}])
  return .ok outputs

/-- gofaster8 counts: the count files as `v1 render --only counts` writes them (`V1.Views.countsOutputs`). -/
def renderCounts (inp : CoreIn) : IO (Except CoreOut (Array (String × String))) := do
 if let .error f ← releaseScope inp then return .error (.ofFindings #[f])
 let limit ← resolveStepTimeoutMs "render_e13" inp.timeoutMs? inp.stepTimeouts
 let some (result,state) ← bounded limit (V1.Views.countsOutputs.run.run {root := inp.tree})
   | return .error (.ofTimeout "render_e13" "native counts generator timed out")
 match result with
 | .error es => return .error (.ofFindings (es.map mapError))
 | .ok outputs =>
  if outputs.size != V1.Views.countFiles.size || outputs.any (fun (_,text) => text.isEmpty) then
   return .error (.ofFindings #[{key := "generator_empty", msg := "counts generator must return every count file"}])
  for p in state.deps do
   if !allowed "counts" p then return .error (.ofFindings #[{key := "input_unwired:" ++ p, msg := "counts generator read an undeclared path"}])
  return .ok outputs

def safeKeys (out : CoreOut) : CoreOut :=
 {out with findings := out.findings.map fun f =>
  if (keyLint f.key).isNone then f else
   match f.key.splitOn ":" with
   | cause :: anchors =>
    {key := mkKey (if isCauseName cause then cause else "input_malformed")
       (anchors.map fun a => if (anchorForm? a).isSome then a else hashAnchor a),
     msg := f.msg ++ " (anchor " ++ f.key ++ ")"}
   | [] => f}

-- Only X03 needs a build workspace, for the judged tree's fresh Lean facts.
-- The view generators themselves create no files or process workspaces.
initialize freshBuildRootRef : IO.Ref (Option System.FilePath) ← IO.mkRef none

def freshBuildRoot (tree : System.FilePath := ".") : IO System.FilePath := do
 let tree ← IO.FS.realPath tree
 if let some root ← freshBuildRootRef.get then
  if !(← pathsOverlapOrSame tree root) then
   let intact ← try
    let resolved ← IO.FS.realPath root
    let metadata ← root.symlinkMetadata
    pure (resolved == root && metadata.type == .dir)
   catch _ => pure false
   if !intact then throw (IO.userError "non-directory fresh facts workspace")
   return root
 let mut host ← IO.FS.realPath "."
 -- A candidate's symlink must not select the workspace, even when it points
 -- outside that candidate. First leave its lexical directory boundary.
 while host == tree || host.toString.startsWith (tree.toString ++ "/") ||
     (← pathsOverlapOrSame tree (host / ".control-work/X03")) do
  match host.parent with
  | some parent =>
   if parent == host then throw (IO.userError "no disjoint fresh facts workspace")
   host := parent
  | none => throw (IO.userError "no disjoint fresh facts workspace")
 let base := host / ".control-work/X03"
 for path in #[host / ".control-work",base] do
  let metadata ← try pure (some (← path.symlinkMetadata)) catch e =>
   match e with
   | .noFileOrDirectory .. => pure none
   | _ => throw e
  if metadata.any (·.type != .dir) then
   throw (IO.userError "non-directory fresh facts workspace")
 IO.FS.createDirAll base
 for n in [:10000] do
  let root := base / s!"fresh-{n}"
  try
   IO.FS.createDir root
   freshBuildRootRef.set (some root)
   return root
  catch _ =>
   if !(← isPathDir root) then throw (IO.userError "cannot reserve fresh facts workspace")
 throw (IO.userError "fresh facts workspace exhausted")

end V1.Controls.Shared.Views
