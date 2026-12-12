import V1.Views.Render

namespace V1.Render
open V1.Views

structure Options where
 tree : System.FilePath
 out : System.FilePath
 release : String := ""
 only : String := "all"
 unit : Option Nat := none
 edition : Bool := false
 deps : Option System.FilePath := none
 deriving Inhabited

def usage := "usage: v1 render TREE OUT --release v1 [--only pages|index|certificate|graph|counts] [--unit I.n] [--scope edition] [--deps FILE]"

def parse (args : List String) : Except String Options := do
 let tree :: out :: rest := args | throw usage
 if tree.startsWith "--" || out.startsWith "--" then throw usage
 let mut opts : Options := {tree := tree, out := out}
 let mut rest := rest
 let mut seen : Array String := #[]
 while !rest.isEmpty do
  let flag :: value :: tail := rest | throw "flag requires a value"
  if seen.contains flag then throw s!"duplicate flag {flag}"
  seen := seen.push flag
  match flag with
  | "--release" => opts := {opts with release := value}
  | "--only" =>
   if !#["pages", "index", "certificate", "graph", "counts"].contains value then throw "unknown --only value"
   opts := {opts with only := value}
  | "--scope" =>
   if value != "edition" then throw "expected --scope edition"
   opts := {opts with edition := true}
  | "--unit" =>
   if !value.startsWith "I." then throw "expected --unit I.n"
   let some n := (drop value 2).toNat? | throw "expected --unit I.n"
   if n == 0 || n > 48 || value != s!"I.{n}" then throw "expected --unit I.1 through I.48"
   opts := {opts with unit := some n}
  | "--deps" => opts := {opts with deps := some value}
  | _ => throw s!"unknown flag {flag}"
  rest := tail
 if !seen.contains "--release" then throw "--release is required"
 if opts.edition && (opts.unit.isSome || opts.only == "pages" || opts.only == "index" || opts.only == "counts") then throw "edition scope writes certificate and graph only"
 if opts.unit.isSome && opts.only != "pages" && opts.only != "all" then throw "--unit selects pages"
 return opts

def causeKey (e : Cause) : String :=
 let cause := if e.condition == "used-here-mismatch" then "used_here_mismatch"
   else if e.condition == "missing" && !(contains e.anchor ".json." || contains e.anchor ".toml.") then "input_missing"
   else if #["unreadable", "invalid-utf8", "symlink"].contains e.condition then "input_unreadable"
   else if e.condition == "empty" then "input_empty" else "input_malformed"
 cause ++ ":" ++ keyToken e.anchor

def run (args : List String) : IO UInt32 := do
 -- I1 step 33: exit-on-panic is set by the v1 and views-test mains, not here (a v1-test worker calling this in-process
 -- kept it for every later suite, so one later panic ended the worker short of its results)
 let opts ← match parse args with
  | .error e => IO.println (messageLine e); IO.println "v1 render: RED"; return 2
  | .ok o => pure o
 if opts.release != "v1" then
  IO.println "input_malformed:--release this checker publishes v1 (Book I) only"
  IO.println "v1 render: RED"
  return 1
 try
  let (result,state) ← (renderOutputs opts.only opts.unit opts.edition #["I"]).run.run {root := opts.tree}
  match result with
  | .error errors =>
   for e in errors do IO.println s!"{causeKey e} {messageLine e.message}"
   IO.println "v1 render: RED"
   return 1
  | .ok outputs =>
   let mut writes := outputs.map fun (path,text) => (opts.out/path,text)
   if let some deps := opts.deps then writes := writes.push (deps,txt (sorted state.deps) ++ "\n")
   writeFiles writes
   IO.println s!"v1 render: PASS ({outputs.size} views written)"
   return 0
 catch _ =>
  IO.println "input_unreadable:render cannot read inputs or write outputs"
  IO.println "v1 render: RED"
  return 1
end V1.Render
