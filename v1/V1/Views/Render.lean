import V1.Views.Checks
import V1.Views.Index
import V1.Views.Counts
namespace V1.Views

@[extern "lean_internal_set_exit_on_panic"]
opaque setExitOnPanic (exit : Bool) : BaseIO Unit

/-- Compute every requested byte before the caller writes anything. `counts` (gofaster8 lane `counts`) writes the
    shipped texts that hold count markers (`countFiles`), each with its markers and README's Book I row filled from
    their sources; it is not part of `all`, whose views are generated whole. -/
def renderOutputs (only : String := "all") (unit : Option Nat := none) (edition : Bool := false)
    (scope : Array String := #["I"]) : M (Array (String × String)) := do
 if !#["all", "pages", "index", "certificate", "graph", "counts"].contains only then badAt "--only" "invalid" "unknown output selection"
 if unit.any (fun n => n == 0 || n > 48) then badAt "--unit" "invalid" "expected I.1 through I.48"
 if edition && (only == "pages" || only == "index" || only == "counts" || unit.isSome) then badAt "--scope" "invalid" "edition scope writes aggregates only"
 if only == "counts" then
  if unit.isSome then badAt "--unit" "invalid" "--unit selects pages"
  return (← countsOutputs)
 let mut outputs := #[]
 if !edition && (only == "all" || only == "pages") then
  let i ← loadInputs unit false scope
  let i := {i with publishedBooks := some scope}
  for n in unit.map (#[·]) |>.getD ((Array.range 48).map (·+1)) do
   outputs := outputs.push (s!"book/I/{pad n}.md", ← page n i)
 if !edition && (only == "all" || only == "index") then
  outputs := outputs ++ (← indexOutputs)
 if only == "all" || only == "certificate" || only == "graph" then
  let i ← loadInputs none (only == "graph") (books.map (·.1)) (!edition) scope
  if only == "all" || only == "certificate" then outputs := outputs.push ("CERTIFICATE.md", ← certificate i)
  if only == "all" || only == "graph" then outputs := outputs.push ("GRAPH.md", ← graph i)
 return outputs

/-- Collapse lexical aliases for output identity. Parent inspection below still
    refuses symlinks; this never changes how a destination is opened. -/
def outputKey (path : System.FilePath) : String := Id.run do
 let mut parts : Array String := #[]
 for part in path.components do
  if part.isEmpty || part == "." then continue
  if part == ".." then
   if !parts.isEmpty && parts.back! != ".." then parts := parts.pop
   else if !path.isAbsolute then parts := parts.push part
  else parts := parts.push part
 return (if path.isAbsolute then "/" else "") ++ txt parts "/"

/-- Preflight every destination and retain rollback bytes before changing any
    output. In-place rendering and --deps use the same transaction. -/
def writeFiles (outputs : Array (System.FilePath × String)) : IO Unit := do
 let cwd ← IO.currentDir
 let mut backups : Array (System.FilePath × Option ByteArray) := #[]
 let mut keys : Array String := #[]
 let mut missingDirs : Array System.FilePath := #[]
 for (path,_) in outputs do
  let key := outputKey (if path.isAbsolute then path else cwd/path)
  if keys.contains key then throw (IO.userError "duplicate output path")
  keys := keys.push key
  let mut at_ := some path
  let mut original : Option ByteArray := none
  while let some p := at_ do
   if p.toString.isEmpty || p.toString == "." then break
   let md ← try pure (some (← p.symlinkMetadata)) catch e =>
    match e with
    | .noFileOrDirectory .. => pure none
    | _ => throw e
   match md with
   | some md =>
    if md.type != (if p == path then .file else .dir) then throw (IO.userError "non-regular output or parent")
    if p == path then original := some (← IO.FS.readBinFile p)
   | none =>
    if p != path && !missingDirs.contains p then missingDirs := missingDirs.push p
   at_ := p.parent
  backups := backups.push (path,original)
 -- Exception handlers observe mutable-let values from try entry. Keep the
 -- rollback journal in local references so writes made before a failure remain
 -- visible to the handler.
 let created ← IO.mkRef (#[] : Array System.FilePath)
 let touched ← IO.mkRef (#[] : Array (System.FilePath × Option ByteArray))
 try
  for dir in missingDirs.qsort (fun a b => a.components.length < b.components.length) do
   IO.FS.createDir dir
   created.modify (·.push dir)
  for ((path,text),(_,original)) in outputs.zip backups do
   touched.modify (·.push (path,original))
   IO.FS.writeFile path text
  -- Distinct names can still denote the same file (hard links, or case aliases).
  -- Verify the complete transaction before accepting it; rollback uses the
  -- original bytes captured before any destination was changed.
  for (path,text) in outputs do
   if (← IO.FS.readBinFile path) != text.toUTF8 then
    throw (IO.userError "output paths alias one another")
 catch e =>
  for (path,original) in (← touched.get).reverse do
   match original with
   | some bytes => IO.FS.writeBinFile path bytes
   | none => if ← path.pathExists then IO.FS.removeFile path
  for dir in (← created.get).reverse do IO.FS.removeDir dir
  throw e

def writeOutputs (out : System.FilePath) (outputs : Array (String × String)) : IO Unit :=
 writeFiles (outputs.map fun (path,text) => (out/path,text))
end V1.Views
