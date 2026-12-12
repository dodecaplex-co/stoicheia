import V1.Common
import V1.Prove
import V1.Agree
import V1.Score
import V1.Cut
import V1.Scan
import V1.Reads
import V1.Controls.X10

/-! I1 step 34 (n1rev/review/PORT.md 2): N1's Tag.lean split. This file is its first part (`checkOwnerWord`,
    `TagInputs`, `loadTagConfig`, `tagTree`) on FIX6C's imports plus `V1.Controls.X10`, so `All -> B04 -> Tag` makes no
    cycle through `V1.Chain` and `V1.Controls.Registry`; `V1/TagRelease.lean` holds the release decision and `runTag`.
    Step 25's keywords redone: `isRulingId` re-added (N1 had deleted it; `V1/Restamp.lean` calls it), `isIsoDate` and
    `hasPending` public. -/

namespace V1

def isRulingId (s : String) : Bool :=
  s.startsWith "R" && s.length ≥ 2 && (s.toList.drop 1).all Char.isDigit

def isIsoDate (s : String) : Bool :=
  match s.toList with
  | [y1,y2,y3,y4,'-',m1,m2,'-',d1,d2] =>
    [y1,y2,y3,y4,m1,m2,d1,d2].all Char.isDigit
  | _ => false

def hasPending (s : String) : Bool :=
  let up := s.toUpper
  (up.splitOn "PENDING").length > 1 || (up.splitOn "TODO").length > 1

def checkOwnerWord (path : System.FilePath) (expectedTreeSha : String) :
    IO (Except String String) := do
  if !(← isRegularFile path) then
    return .error s!"missing owner-word file: {path}"
  let text ← match ← readUtf8File path with
    | .ok s => pure s
    | .error e => return .error e
  let doc ← match parseTomlStr text with
    | .ok d => pure d
    | .error e => return .error s!"{path}: {e}"
  let reqStr := fun (k : String) =>
    match valFieldStr? doc k with
    | some s =>
      let t := trimStr s
      if t.isEmpty then Except.error s!"{path}: empty {k}" else Except.ok t
    | none => Except.error s!"{path}: missing string field '{k}'"
  let check : Except String String := do
    let tag ← reqStr "tag"
    let sha ← reqStr "tree_sha256"
    let ruling ← reqStr "ruling"
    let date ← reqStr "date"
    let owner ← reqStr "owner"
    let words ← reqStr "words"
    if tag.any Char.isWhitespace || hasPending tag then
      throw s!"{path}: invalid tag '{tag}'"
    if !isHexLower64 sha then
      throw s!"{path}: invalid tree_sha256 '{sha}'"
    if sha != expectedTreeSha then
      throw s!"{path}: tree_sha256 {sha} != tree {expectedTreeSha}"
    if V1.Controls.X10.isPlaceholderOrDryRun tag ruling owner words then
      throw s!"{path}: placeholder or dry-run owner word refused (ruling='{ruling}', tag='{tag}')"
    if !V1.Controls.X10.isValidOwnerRulingId ruling then
      throw s!"{path}: invalid ruling '{ruling}' (expected R<3+ digits>[.<item>])"
    if !isIsoDate date then
      throw s!"{path}: invalid date '{date}' (expected YYYY-MM-DD)"
    if hasPending owner || hasPending words then
      throw s!"{path}: owner/words still pending"
    return s!"{tag} ({ruling}, {date})"
  return check

structure TagInputs where
  includeFile : System.FilePath
  namesFile : System.FilePath
  allowFile : System.FilePath
  ownerWordFile : System.FilePath
  unitReadsDir : System.FilePath
  heathDir? : Option System.FilePath := none
  gateFile? : Option System.FilePath := none
  bindersFile? : Option System.FilePath := none
  readFiles : Array System.FilePath
  deriving Inhabited

private def resolveRel (base : System.FilePath) (raw : String) : System.FilePath :=
  let p := System.FilePath.mk raw
  if p.isAbsolute then p else base / p

private def loadTagConfig (cfgPath baseDir : System.FilePath) : IO (Except String TagInputs) := do
  let text ← match ← readUtf8File cfgPath with
    | .ok s => pure s
    | .error e => return .error e
  let doc ← match parseTomlStr text with
    | .ok d => pure d
    | .error e => return .error s!"{cfgPath}: {e}"
  let reqFile := fun (k : String) =>
    match valFieldStr? doc k with
    | some s => Except.ok (resolveRel baseDir s)
    | none => Except.error s!"{cfgPath}: missing '{k}'"
  let optFile := fun (k : String) =>
    (valFieldStr? doc k).map (resolveRel baseDir)
  let parsed : Except String TagInputs := do
    let inc ← reqFile "include"
    let names ← reqFile "names"
    let allow ← reqFile "allow"
    let owner ← reqFile "owner_word"
    let unitReads ← reqFile "unit_reads"
    let heathDir? := optFile "heath"
    let gateFile? := optFile "gate"
    let some readsVal := valField? doc "reads" >>= valList?
      | throw s!"{cfgPath}: missing 'reads' array"
    let mut reads : Array System.FilePath := #[]
    for rv in readsVal do
      let some rs := valStr? rv | throw s!"{cfgPath}: read entry is not a string"
      reads := reads.push (resolveRel baseDir rs)
    return {
      includeFile := inc
      namesFile := names
      allowFile := allow
      ownerWordFile := owner
      unitReadsDir := unitReads
      heathDir?
      gateFile?
      readFiles := reads
    }
  return parsed

def tagTree (tree : System.FilePath) (inputs : TagInputs)
    (workDir? : Option System.FilePath := none)
    (cutOut? : Option System.FilePath := none) : IO (Outcome × String) := do
  let treeSha ← match ← treeSha256 tree with
    | .ok s => pure s
    | .error e => return (.badInput, e)

  if inputs.readFiles.size < 2 then
    return (.badInput, s!"need at least 2 reader outputs, got {inputs.readFiles.size}")
  if !(← isPathDir inputs.unitReadsDir) then
    return (.badInput, s!"missing required unit-reads directory: {inputs.unitReadsDir}")
  for p in #[inputs.includeFile, inputs.namesFile, inputs.allowFile, inputs.ownerWordFile] ++ inputs.readFiles do
    if !(← isRegularFile p) then
      return (.badInput, s!"missing required file: {p}")

  let work ← match workDir? with
    | some d => pure d
    | none => defaultWorkDir tree
  if ← workOverlapsTree tree work then
    return (.badInput, s!"work directory overlaps source tree: {work}")
  let cutDir ← match cutOut? with
    | some c =>
      if ← pathsOverlapOrSame tree c then
        return (.badInput, s!"cut output overlaps source tree: {c}")
      if ← pathsOverlapOrSame work c then
        return (.badInput, s!"cut output overlaps work directory: {c}")
      pure c
    | none =>
      let tmp := work / "tag-cut"
      removePathRec tmp
      pure tmp

  let cutWork := work / "cut-work"
  let (cOut, cMsg) ← cutTree tree inputs.includeFile cutDir
  let (pOut, pMsg) ← if cOut == .pass then
      proveTree cutDir (some cutWork) false inputs.bindersFile?
    else
      pure (.fail, "skipped (cut failed)")
  let (aOut, aMsg) ← if cOut == .pass then
      agreeTree cutDir (some cutWork)
    else
      pure (.fail, "skipped (cut failed)")
  let (uOut, uMsg) ← if cOut == .pass then
      readsTree cutDir inputs.unitReadsDir inputs.heathDir? inputs.gateFile? (some cutWork) true
    else
      pure (.fail, "skipped (cut failed)")
  let (sOut, sMsg) ← if cOut == .pass then
      scanDir cutDir inputs.namesFile inputs.allowFile
    else
      pure (.fail, "skipped (cut failed)")
  let (rOut, rMsg) ← scoreFiles inputs.readFiles (some treeSha)
  let ownerRes ← checkOwnerWord inputs.ownerWordFile treeSha

  if cutOut?.isNone then
    removePathRec cutDir

  let mut gatesOk := true
  let mut firstTimeout? : Option String := none
  let mut parts : Array String := #[]
  for (name, o, msg) in #[
    ("cut", cOut, cMsg),
    ("prove", pOut, pMsg),
    ("agree", aOut, aMsg),
    ("reads", uOut, uMsg),
    ("scan", sOut, sMsg),
    ("score", rOut, rMsg)
  ] do
    if o != .pass then
      gatesOk := false
      if let some st := o.timeoutStep? then
        if firstTimeout?.isNone then firstTimeout? := some st
        eprintln s!"TAG_GATE {name}: {o.label}: {msg}"
      else
        eprintln s!"TAG_GATE {name}: FAIL: {msg}"
    parts := parts.push s!"{name}={o.label}"

  match ownerRes with
  | .ok info =>
    parts := parts.push s!"owner=PASS({info})"
  | .error e =>
    gatesOk := false
    eprintln s!"TAG_GATE owner: FAIL: {e}"
    parts := parts.push "owner=FAIL"

  let sha12 := String.ofList (treeSha.toList.take 12)
  let detail := s!"tree={sha12}; " ++ String.intercalate " " parts.toList
  if gatesOk then
    return (.pass, detail)
  else if let some st := firstTimeout? then
    return (.timeout st, s!"unchecked: timeout ({detail})")
  else
    return (.fail, detail)

end V1
