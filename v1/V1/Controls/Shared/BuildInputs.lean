import V1.Controls.Core

namespace V1.Controls.Shared
open V1 V1.Chain V1.Controls

/-- The staged builder accepts a declarative, local package only. In particular,
    candidate-controlled output paths cannot reconnect a fresh stage to candidate caches. -/
def validateBuildConfig (txt : String) : Except String Unit := do
  let doc ← parseTomlStr txt
  let some fields := valDict? doc | throw "expected a package table"
  let allowed := #["name", "version", "defaultTargets", "lean_lib", "lean_exe", "srcDir", "precompileModules"]
  for (k, _) in fields do
    if !allowed.contains k then throw s!"unsupported staged package field '{k}'"
  if (valField? doc "srcDir").isSome && valFieldStr? doc "srcDir" != some "." then
    throw "staged package srcDir must be '.'"
  let validName := fun (s : String) => !s.isEmpty && (s.splitOn ".").all fun p =>
    !p.isEmpty && p.toList.all (fun c => c.isAlphanum || c == '_' || c == '\'')
  for group in #["lean_lib", "lean_exe"] do
    if let some value := valField? doc group then
      let some targets := valList? value | throw s!"{group} must be an array"
      for target in targets do
        let some fs := valDict? target | throw s!"{group} target must be a table"
        let allowed := if group == "lean_lib" then #["name", "roots", "globs", "srcDir", "precompileModules"] else #["name", "root", "srcDir"]
        for (k, _) in fs do
          if !allowed.contains k then throw s!"unsupported staged {group} field '{k}'"
        let some name := valFieldStr? target "name" | throw "target requires a name"
        if !validName name then throw "unsafe staged target name"
        if (valField? target "srcDir").isSome && valFieldStr? target "srcDir" != some "." then
          throw "staged target srcDir must be '.'"
        if let some root := valField? target "root" then
          if (valStr? root).all (fun s => !validName s) then throw "unsafe module root"
        if let some roots := valField? target "roots" then
          let some xs := valList? roots | throw "roots must be a list"
          if xs.any (fun x => (valStr? x).all (fun s => !validName s)) then throw "unsafe module root"
        -- I0 04i (bundle 2: the edition's own lakefile has `globs = ["Staging.*"]`): a glob is a module pattern only, a
        -- module name, or one followed by `.*` or `.+` (Lake's forms); never a path, so it cannot leave `srcDir = "."`.
        if let some globs := valField? target "globs" then
          let some xs := valList? globs | throw "globs must be a list"
          let globOk := fun (s : String) =>
            let stem := if s.endsWith ".*" || s.endsWith ".+" then String.ofList (s.toList.dropLast.dropLast) else s
            validName stem
          if xs.any (fun x => match valStr? x with | some s => !globOk s | none => true) then throw "unsafe module glob"
  return ()

/-- Run before copying or building. Unsupported configuration is red, never silently ignored. -/
def validateBuildInputs (tree : System.FilePath) : IO (Except Finding Unit) := do
  if (← (tree / "lakefile.lean").pathExists) || (← isSymlinkPath (tree / "lakefile.lean")) then
    return .error (inputMalformed "lakefile.lean" "executable Lake configuration is not admitted in a staged build")
  let read := fun rel => (CoreIn.readDeclared { (default : CoreIn) with tree } rel)
  let txt ← match ← read "lakefile.toml" with
    | .error f => return .error f | .ok t => pure t
  if let .error e := validateBuildConfig txt then return .error (inputMalformed "lakefile.toml" e)
  let tc ← match ← read "lean-toolchain" with
    | .error f => return .error f | .ok t => pure t
  if trimStr tc != "leanprover/lean4:v" ++ Lean.versionString then
    return .error (inputMalformed "lean-toolchain" "staged build must use the installed checker's toolchain")
  if (← (tree / "lake-manifest.json").pathExists) || (← isSymlinkPath (tree / "lake-manifest.json")) then
    let txt ← match ← read "lake-manifest.json" with
      | .error f => return .error f | .ok t => pure t
    let doc ← match parseJsonStr txt with
      | .error e => return .error (inputMalformed "lake-manifest.json" e) | .ok d => pure d
    let some packages := valField? doc "packages" >>= valList?
      | return .error (inputMalformed "lake-manifest.json" "missing package inventory")
    if !packages.isEmpty then return .error (inputMalformed "lake-manifest.json" "external packages are not admitted")
  return .ok ()

end V1.Controls.Shared
