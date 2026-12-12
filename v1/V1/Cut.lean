import V1.Common
import Verify.Pattern
-- acceptance begin
import V1.Accept
-- acceptance end

namespace V1

def isForbiddenScript (path : String) : Bool :=
  match path.toList.reverse with
  | c1 :: c2 :: '.' :: _ =>
    (c2.toLower == 'p' && c1.toLower == 'y') ||
    (c2.toLower == 's' && c1.toLower == 'h')
  | _ => false

theorem py_is_forbidden (s : String) : isForbiddenScript (s ++ ".py") = true := by
  simp [isForbiddenScript, String.toList_append]

theorem sh_is_forbidden (s : String) : isForbiddenScript (s ++ ".sh") = true := by
  simp [isForbiddenScript, String.toList_append]

private def hasWildcard (s : String) : Bool :=
  s.contains '*'

private def isValidIncludePat (s : String) : Bool :=
  !s.startsWith "/" && !s.contains '\\' && s != "MANIFEST.tsv" &&
  !(s.splitOn "/").contains ".." && !(s.splitOn "/").contains "."

private def isReservedOutputPath (rel : String) : Bool :=
  rel == "MANIFEST.tsv" || rel.toLower == "manifest.tsv"

def parseIncludeText (text : String) : Except String (Array (Verify.Pattern × String)) := do
  let mut rules := #[]
  for raw in (text.replace "\r\n" "\n").splitOn "\n" do
    let t := trimStr raw
    if t.isEmpty || t.startsWith "#" then continue
    let body := if t.startsWith "!" then String.ofList (t.toList.drop 1) else t
    if body.isEmpty || !isValidIncludePat body then throw s!"invalid include rule: {t}"
    rules := rules.push (Verify.Pattern.parse t, t)
  if rules.isEmpty then throw "empty include file"
  return rules

def includedBy (rules : Array (Verify.Pattern × String)) (rel : String) : Bool :=
  rules.foldl (fun yes (pat, _) => if pat.matchesChars rel.toList.toArray then !pat.exclusion else yes) false

private def parseIncludeFile (includePath : System.FilePath) : IO (Except String (Array (Verify.Pattern × String))) := do
  match ← readUtf8File includePath with
  | .error e => return .error e
  | .ok text => return parseIncludeText text

def cutTree (tree includePath outDir : System.FilePath) : IO (Outcome × String) := do
  if !(← isPathDir tree) || (← isSymlinkPath tree) then
    return (.badInput, s!"not a directory: {tree}")
  if !(← isRegularFile includePath) then
    return (.badInput, s!"missing include file: {includePath}")
  let outExists ← try
    let _ ← outDir.symlinkMetadata
    pure true
  catch _ => pure false
  if outExists then
    return (.badInput, s!"output directory already exists: {outDir}")

  let rules ← match ← parseIncludeFile includePath with
    | .ok rs => pure rs
    | .error e => return (.badInput, e)

  let allEntries ← walkTreeEntries tree defaultSkipDirs
  let mut matchedRule : Array Bool := Array.replicate rules.size false
  let mut selected : Array String := #[]
  let mut nonRegular : Array String := #[]
  for (rel, kind) in allEntries do
    let chars := rel.toList.toArray
    let mut included := false
    for idx in [:rules.size] do
      let (pat, _) := rules[idx]!
      if pat.matchesChars chars then
        matchedRule := matchedRule.set! idx true
        included := !pat.exclusion
    if included then
      match kind with
      | .file => selected := selected.push rel
      | .symlink | .other => nonRegular := nonRegular.push rel

  -- Literal positive rules that match zero entries in TREE are errors
  let mut missingLiterals : Array String := #[]
  for idx in [:rules.size] do
    let (pat, raw) := rules[idx]!
    if !pat.exclusion && !hasWildcard raw && !matchedRule[idx]! then
      missingLiterals := missingLiterals.push raw
  if !missingLiterals.isEmpty then
    for m in missingLiterals do eprintln s!"missing included file: {m}"
    return (.fail, s!"missing included files: {String.intercalate ", " missingLiterals.toList}")

  if !nonRegular.isEmpty then
    for nr in nonRegular do eprintln s!"non-regular/symlink path in cut: {nr}"
    return (.fail, s!"refused {nonRegular.size} non-regular/symlink path(s): {String.intercalate ", " nonRegular.toList}")

  if selected.isEmpty then
    return (.fail, "include matched 0 files")

  let reserved := selected.filter isReservedOutputPath
  if !reserved.isEmpty then
    for r in reserved do eprintln s!"reserved manifest path in cut: {r}"
    return (.fail, s!"refused reserved output path(s): {String.intercalate ", " reserved.toList}")

  let forbidden := selected.filter isForbiddenScript
  if !forbidden.isEmpty then
    for f in forbidden do eprintln s!"forbidden script in cut: {f}"
    return (.fail, s!"refused {forbidden.size} forbidden script(s): {String.intercalate ", " forbidden.toList}")

  -- acceptance begin
  -- The acceptance record is the cut's own (V1/Accept.lean): generated, never copied from the tree or edited by hand.
  if selected.contains Accept.recordPath then
    eprintln s!"reserved generated path in cut: {Accept.recordPath}"
    return (.fail, s!"refused the reserved path {Accept.recordPath}: the cut generates the acceptance record")
  let makeRecord ← isRegularFile (tree / ".git/HEAD")
  -- acceptance end

  try
    let mut manifest := "path\tsha256\n"
    let mut rows : Array (String × String) := #[]
    for rel in selected do
      let src := tree / rel
      let dst := outDir / rel
      if let some parent := dst.parent then
        IO.FS.createDirAll parent
      let bytes ← IO.FS.readBinFile src
      IO.FS.writeBinFile dst bytes
      let dig := Base.Sha256.digest bytes
      rows := rows.push (rel, dig)

    -- acceptance begin
    -- A cut of a git checkout gets the record of its own files and HEAD, listed in MANIFEST.tsv like every file.
    let mut note := ""
    if makeRecord then
      let (text, failing) ← Accept.record tree outDir
      let dst := outDir / Accept.recordPath
      if let some parent := dst.parent then
        IO.FS.createDirAll parent
      IO.FS.writeFile dst text
      rows := (rows.push (Accept.recordPath, Base.Sha256.digest text.toUTF8)).qsort (fun a b => a.1 < b.1)
      note := s!"; acceptance record generated ({failing} failing)"
    -- acceptance end
    for (rel, dig) in rows do
      manifest := manifest ++ rel ++ "\t" ++ dig ++ "\n"

    let manifestPath := outDir / "MANIFEST.tsv"
    IO.FS.writeFile manifestPath manifest
    let mSha := Base.Sha256.digest manifest.toUTF8
    let mPrefix := String.ofList (mSha.toList.take 12)
    return (.pass, s!"{selected.size} files copied{note}; MANIFEST.tsv sha256={mPrefix}")
  catch e =>
    return (.badInput, s!"cannot write cut output {outDir}: {e}")

def runCut (args : List String) : IO UInt32 := do
  match args with
  | [tree, inc, out] =>
    if tree.startsWith "-" || inc.startsWith "-" || out.startsWith "-" then
      return ← printSummary "cut" .badInput "usage: v1 cut TREE INCLUDE OUT"
    let (o, detail) ← cutTree tree inc out
    printSummary "cut" o detail
  | _ => printSummary "cut" .badInput "usage: v1 cut TREE INCLUDE OUT"

end V1
