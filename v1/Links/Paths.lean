import Links.Text
namespace Links

structure Arguments where
  root : String
  files : Array String := #[]
  deriving Repr, BEq

inductive Call where
  | usage
  | valid (args : Arguments)
  deriving Repr, BEq

def parseArgs (args : List String) : Call := Id.run do
  let mut root := ""
  let mut files := #[]
  let mut options := true
  let mut needRoot := false
  for arg in args do
    if needRoot then
      root := arg
      needRoot := false
    else if options && arg == "--root" then needRoot := true
    else if options && arg == "--" then options := false
    else if options && arg.startsWith "-" then return .usage
    else files := files.push arg
  if needRoot || root == "" then return .usage
  return .valid {root, files}

def components (s : String) : List String :=
  (s.splitOn "/").filter (fun p => p != "" && p != ".")

/-- Absolute POSIX lexical normalization: no symlink resolution. -/
def normalize (s : String) : String := Id.run do
  let mut parts : Array String := #[]
  for p in components s do
    if p == ".." then parts := parts.pop
    else parts := parts.push p
  return "/" ++ String.intercalate "/" parts.toList

def parentPath (s : String) : String :=
  "/" ++ String.intercalate "/" (components s).dropLast

def appendPath (base tail : String) : String :=
  if tail.startsWith "/" then normalize tail else normalize (base ++ "/" ++ tail)

def relativeParts (root path : String) : Option (List String) :=
  let r := components root
  let p := components path
  if r.isPrefixOf p then some (p.drop r.length) else none

def display (root path : String) : String :=
  match relativeParts root path with
  | none => path
  | some [] => "."
  | some xs => String.intercalate "/" xs

def fragmentPage (root source : String) : String := Id.run do
  let parts := (display root source).splitOn "/"
  let roman := fun (s : String) => !s.isEmpty && s.toList.all (fun c => c == 'I' || c == 'V' || c == 'X')
  match parts with
  | ["mishnah", "intro", name] =>
    if name.endsWith ".md" then
      let book := String.ofList (name.toList.dropLast.dropLast.dropLast)
      if roman book then return appendPath root s!"book/{book}/index.md"
  | [family, book, name] =>
    if (family == "mishnah" || family == "reading") && roman book && name.endsWith ".md" then
      let number := String.ofList (name.toList.dropLast.dropLast.dropLast)
      if !number.isEmpty && number.toList.all decimal then return appendPath root s!"book/{book}/{number}.md"
  | _ => pure ()
  return source

def included (target : String) : Bool := Id.run do
  let s := strip target
  if s.isEmpty || s.startsWith "//" then return false
  let a := chars s
  if asciiAlpha a[0]! then
    let endPos := skip a 1 (fun c => asciiAlpha c || asciiDigit c || c == '+' || c == '.' || c == '-')
    if a[endPos]? == some ':' then return false
  return true

def splitFirst (s : String) (c : Char) : String × String := Id.run do
  let a := chars s
  match findChars a #[c] 0 with
  | none => return (s, "")
  | some i => return (slice a 0 i, slice a (i+1) a.size)

def splitTarget (target : String) : String × String :=
  let (p,a) := splitFirst (strip target) '#'
  (percentDecode (splitFirst p '?').1, percentDecode a)

def targetPath (root page path : String) : String :=
  if path == "" then normalize page
  else if path.startsWith "/" then normalize (root ++ "/" ++ path)
  else appendPath (parentPath page) path

def isMarkdown (path : String) : Bool := Id.run do
  let name := (components path).getLast?.getD ""
  let a := chars name
  let mut lastDot : Option Nat := none
  for i in [:a.size] do
    if a[i]! == '.' then lastDot := some i
  match lastDot with
  | none => return false
  | some i => return i > 0 && i+1 < a.size && slice a i a.size == ".md"

def rawLineCount (b : ByteArray) : Nat := Id.run do
  let mut n := 0
  for c in b do if c == 10 then n := n+1
  return n + (if b.size > 0 && b[b.size-1]! != 10 then 1 else 0)

def lineAnchor (s : String) : Option (String × String) := Id.run do
  let a := chars s
  if a[0]? != some 'L' then return none
  let stop := skip a 1 decimal
  if stop == 1 then return none
  let first := slice a 1 stop
  let mut i := stop
  if a[i]? == some 'C' then
    let stop := skip a (i+1) decimal
    if stop == i+1 then return none
    i := stop
  let mut last := first
  if a[i]? == some '-' && a[i+1]? == some 'L' then
    let stop := skip a (i+2) decimal
    if stop == i+2 then return none
    last := slice a (i+2) stop
    i := stop
    if a[i]? == some 'C' then
      let stop := skip a (i+1) decimal
      if stop == i+1 then return none
      i := stop
  if i != a.size then return none
  return some (first,last)

def decimalNat (s : String) : Except ReadFailure Nat := do
  let a := chars s
  if a.size > 4300 then throw .value
  return a.foldl (fun n c => n*10 + UnicodeData.decimal_values[c.toNat]?.getD 0) 0

/-- Discovery order compares components, not a slash-joined string. -/
def sortedPaths (paths : Array String) : Array String := Id.run do
  let mut seen : Std.HashSet String := {}
  let mut out := #[]
  for p in paths do
    if !seen.contains p then
      seen := seen.insert p
      out := out.push p
  return out.qsort (fun a b => compare (components a) (components b) == .lt)

def skipDirs : List String := [".claude", ".git", ".lake", "__pycache__", "node_modules"]

inductive WalkAction where
  | skip | enter | take
  deriving Repr, BEq

def walkAction (name : String) (isDirectory isSymlink : Bool) : WalkAction :=
  if isDirectory then
    if isSymlink || skipDirs.contains name then .skip else .enter
  else if name.endsWith ".md" then .take else .skip

def inventoryPaths (root : String) (bytes : ByteArray) : Except ReadFailure (Array String) := do
  let some s := String.fromUTF8? bytes | throw .invalidUtf8
  return ((s.splitOn (String.singleton '\x00')).filter (· != "")).toArray.map fun p =>
    root ++ (if root == "/" then "" else "/") ++ String.intercalate "/" (components p)

inductive LinkNode where
  | ordinary
  | link (target : String)
  deriving Repr, BEq, Inhabited

inductive ResolveStop where
  | need (path : String)
  | failure (error : ReadFailure)
  deriving Repr, BEq

/-- Non-strict POSIX resolution, with symlink data supplied by Main. Unlike realpath(3),
    missing components may subsequently be cancelled by '..'; cycles are logical,
    not an arbitrary kernel traversal-count limit. -/
partial def resolveParts (lookup : String → Except ResolveStop LinkNode)
    (base : String) (parts : List String) : StateT (Std.HashMap String (Option String)) (Except ResolveStop) String := do
  let mut current := base
  for part in parts do
    if part == "" || part == "." then continue
    if part == ".." then
      current := parentPath current
      continue
    let next := appendPath current part
    match ← lookup next with
    | .ordinary => current := next
    | .link target =>
      match (← get)[next]? with
      | some none => throw (.failure .runtime)
      | some (some path) => current := path
      | none =>
        modify (·.insert next none)
        let path ← resolveParts lookup (if target.startsWith "/" then "/" else current) (target.splitOn "/")
        modify (·.insert next (some path))
        current := path
  return current

def resolveUsing (lookup : String → Except ResolveStop LinkNode) (cwd path : String) : Except ResolveStop String := do
  if path.contains '\x00' then throw (.failure .value)
  let absolute := if path.startsWith "/" then path else cwd ++ "/" ++ path
  return (← (resolveParts lookup "/" (absolute.splitOn "/")).run {}).1

def resolveKnown (known : Std.HashMap String LinkNode) (cwd path : String) : Except ResolveStop String :=
  resolveUsing (fun p => match known[p]? with | some node => .ok node | none => .error (.need p)) cwd path
end Links
