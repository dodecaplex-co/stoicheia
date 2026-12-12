import V1.Controls.B06
import V1.Cut
import Verify.Pattern

namespace V1.Controls.B18
open V1 V1.Chain V1.Controls B06

/-! ## Core -/

def canonicalRel (s : String) : Bool :=
  !s.isEmpty && !(System.FilePath.mk s).isAbsolute && !s.contains '\\' && !s.contains '\x00' &&
  !s.contains ':' && !(s.toList.any Char.isWhitespace) &&
  (s.splitOn "/").all (fun c => !c.isEmpty && c != "." && c != "..")

/-- A packet directory must be wholly regular and inside the packet; never follow Git alternates. -/
def packetDir (inp : CoreIn) (rel : String) : CheckM System.FilePath := do
  let a := "evidence/" ++ rel
  let some root := inp.evidence? | stop (inputMissing "--evidence" "packet required")
  require a (canonicalRel rel)
  let es ← checked (← listEvidence inp rel)
  if es.isEmpty then stop (inputEmpty a "empty packet directory")
  return root / rel

/-- Read-only Git, with ambient repository/configuration/replacement state disabled. -/
def gitRead (inp : CoreIn) (repo : System.FilePath) (step : String) (args : Array String)
    (allowOne : Bool := false) (allowMissing : Bool := false) : CheckM ProcResult := do
  let env := #["GIT_DIR", "GIT_WORK_TREE", "GIT_COMMON_DIR", "GIT_OBJECT_DIRECTORY", "GIT_ALTERNATE_OBJECT_DIRECTORIES",
    "GIT_INDEX_FILE", "GIT_CONFIG", "GIT_CONFIG_COUNT", "GIT_CONFIG_PARAMETERS", "GIT_NAMESPACE", "GIT_REPLACE_REF_BASE", "GIT_SHALLOW_FILE"]
  let extra := env.map (fun k => (k, none)) ++ #[
    ("GIT_CONFIG_NOSYSTEM", some "1"), ("GIT_CONFIG_GLOBAL", some "/dev/null"),
    ("GIT_NO_REPLACE_OBJECTS", some "1"), ("GIT_NO_LAZY_FETCH", some "1"),
    ("GIT_TERMINAL_PROMPT", some "0"), ("GIT_OPTIONAL_LOCKS", some "0")]
  let action : IO (Except Finding ProcResult) := do
    try
      return .ok (← runProcTimed "git" (#["--no-replace-objects", "--git-dir", repo.toString,
        "-c", "core.fsmonitor=false", "-c", "core.hooksPath=/dev/null"] ++ args) none extra
        (some (← resolveStepTimeoutMs step inp.timeoutMs? inp.stepTimeouts)))
    catch _ => return .error (finding ("git_failed:" ++ step) "cannot invoke read-only git")
  let r ← checked (← action)
  if r.timedOut then throw (CoreOut.ofTimeout step "git read exceeded its bound")
  if r.exitCode != 0 && !(allowOne && r.exitCode == 1) && !(allowMissing && r.exitCode == 128) then
    stop (finding ("git_failed:" ++ step) s!"git read exit {r.exitCode}")
  return r

/-- Repository metadata must not turn read-only Git into a candidate-supplied program or an outside read. -/
def validateRepository (repo : System.FilePath) (anchor : String) : CheckM Unit := do
  let action : IO (Except Finding Unit) := do
    try
      if (← repo.symlinkMetadata).type != .dir then
        return .error (inputUnreadable anchor "repository is not a real directory")
      for (rel, kind) in ← walkTreeEntries repo [] [] true do
        if kind != .file then return .error (inputUnreadable anchor "repository symlink or special file refused")
      return .ok ()
    catch _ => return .error (inputUnreadable anchor "repository metadata unreadable")
  checked (← action)
  for name in #["objects/info/alternates", "objects/info/http-alternates", "info/grafts", "shallow", "commondir"] do
    if ← (repo / name).pathExists then stop (inputUnreadable (anchor ++ "/" ++ name) "external or truncated Git history refused")
  -- Config is data, never policy: reject include/object indirection before invoking Git.
  if ← isRegularFile (repo / "config") then
    let text ← match ← readUtf8File (repo / "config") with
      | .ok t => pure t
      | .error _ => stop (inputUnreadable (anchor ++ "/config") "repository configuration unreadable")
    if text.isEmpty then stop (inputEmpty (anchor ++ "/config") "empty repository configuration")
    let low := text.toLower
    for token in #["include", "worktree", "extension", "alternate", "fsmonitor", "filter", "promisor"] do
      if containsSub low token then stop (inputUnreadable (anchor ++ "/config") "unsafe Git configuration")

def repository (inp : CoreIn) (d : Base.Value) : CheckM System.FilePath := do
  let rel ← str "evidence/cutover/cutover.toml" d "git_dir"
  let repo ← packetDir inp rel
  validateRepository repo ("evidence/" ++ rel)
  return repo

/-- Project precisely the installed cut include list, without staging or writing in the candidate.
    One-unit fixtures use their explicit tiny include list, as the spec prescribes. -/
def projection (inp : CoreIn) : CheckM (Array (String × String)) := do
  let includeText ← if inp.fixtureMode then treeText inp "v1/book-I-include.txt" else do
    let some root ← checkerInstallRoot? | stop (inputMissing "checker/install" "installed checker required")
    let r ← readUtf8File (root / "book-I-include.txt")
    match r with | .ok t => pure t | .error _ => stop (inputUnreadable "checker/book-I-include.txt" "installed include unreadable")
  let rules := (splitNonEmptyLines includeText).filter (fun s => !s.startsWith "#")
  require "checker/book-I-include.txt" (!rules.isEmpty && rules.all (fun s => canonicalRel (if s.startsWith "!" then String.ofList (s.toList.drop 1) else s)))
  let action : IO (Except Finding (Array (String × WalkEntryKind))) := do
    try return .ok (← walkTreeEntries inp.tree defaultSkipDirs)
    catch _ => return .error (inputUnreadable "tree/files" "cannot enumerate cut source")
  let es ← checked (← action)
  let mut selected := #[]
  let mut hits := Array.replicate rules.size false
  for (rel, kind) in es do
    let mut included := false
    for i in [:rules.size] do
      let rule := Verify.Pattern.parse rules[i]!
      if rule.matches rel then
        included := !rule.exclusion
        hits := hits.set! i true
    if included then
      if kind != .file then stop (inputUnreadable "cut/files" s!"nonregular cut source: {rel}")
      let anchor := if (anchorForm? rel).isSome then rel else "./" ++ rel
      if isForbiddenScript rel || rel.toLower == "manifest.tsv" then malformed anchor
      let action : IO (Except Finding String) := do
        try return .ok (sha256Hex (← IO.FS.readBinFile (inp.tree / rel)))
        catch _ => return .error (inputUnreadable anchor "cut source unreadable")
      selected := selected.push (rel, ← checked (← action))
  for i in [:rules.size] do
    if !rules[i]!.startsWith "!" && !rules[i]!.contains '*' && !hits[i]! then
      let anchor := if (anchorForm? rules[i]!).isSome then rules[i]! else "./" ++ rules[i]!
      stop (inputMissing anchor "included source absent")
  if selected.isEmpty then stop (inputEmpty "cut/files" "empty cut projection")
  let manifest := "path\tsha256\n" ++ String.join (selected.toList.map (fun (p, h) => p ++ "\t" ++ h ++ "\n"))
  return (selected.push ("MANIFEST.tsv", sha256Hex manifest.toUTF8)).qsort (fun a b => a.1 < b.1)

def directoryHashes (inp : CoreIn) (rel : String) : CheckM (Array (String × String)) := do
  let dir ← packetDir inp rel
  let files ← checked (← listEvidence inp rel)
  let mut out := #[]
  for f in files do
    let fileRel := String.ofList (f.toList.drop ("evidence/" ++ rel ++ "/").length)
    let action : IO (Except Finding String) := do
      try return .ok (sha256Hex (← IO.FS.readBinFile (dir / fileRel)))
      catch _ => return .error (inputUnreadable f "packet bytes unreadable")
    out := out.push (fileRel, ← checked (← action))
  return out

def hashesDigest (hs : Array (String × String)) : String :=
  sha256Hex (String.join (hs.toList.map (fun (p, h) => h ++ "  " ++ p ++ "\n"))).toUTF8

/-- `cut_tree_sha256` is `treeSha256` of `cut_dir` (B-18 part 3; review W05 fix 01). The cut's `v1/`, which
    `treeSha256` leaves out, is still compared file by file with the projection. -/
def cutDigest (inp : CoreIn) (rel : String) : CheckM String := do
  let dir ← packetDir inp rel
  let action : IO (Except Finding String) := do
    try
      match ← treeSha256 dir with
      | .ok h => return .ok h
      | .error _ => return .error (inputUnreadable ("evidence/" ++ rel) "packet cut digest unreadable")
    catch _ => return .error (inputUnreadable ("evidence/" ++ rel) "packet cut digest unreadable")
  checked (← action)

def core (inp : CoreIn) : IO CoreOut := finish do
  let pa := "policy/PUBLIC-CUT.toml"
  let ea := "evidence/cutover/cutover.toml"
  let p ← policyToml inp "PUBLIC-CUT.toml"
  let d ← evidenceToml inp "cutover/cutover.toml"
  let pin ← str pa p "public_main_pin"
  let auth ← str pa p "pin_authority"
  let publicRepo ← str pa p "public_repo"
  require pa (publicRepo == "dodecaplex-co/stoicheia")
  if !hex40 pin || (trimStr auth).isEmpty then return #[finding "pin_malformed" "public main pin or authority invalid"]
  let commit ← str ea d "commit"
  if !hex40 commit then return #[finding ("not_commit:" ++ hashAnchor commit) "commit must be a full object id"]
  let repo ← repository inp d
  let pinType ← gitRead inp repo "pin_object" #["cat-file", "-t", pin]
  if trimStr pinType.stdout != "commit" then return #[finding "pin_malformed" "public pin is not a commit object"]
  let typ ← gitRead inp repo "object_type" #["cat-file", "-t", commit] false true
  if typ.exitCode != 0 || trimStr typ.stdout != "commit" then
    return #[finding ("not_commit:" ++ hashAnchor commit) "prepared object is not a commit"]
  let obj ← gitRead inp repo "commit_object" #["cat-file", "-p", commit]
  let headers := ((obj.stdout.splitOn "\n\n").headD "").splitOn "\n"
  let parents := headers.filter (·.startsWith "parent ") |>.map (fun s => String.ofList (s.toList.drop 7))
  let mut fs := #[]
  if parents.length != 1 then fs := fs.push (finding "parents" s!"expected one parent, found {parents.length}")
  else if parents.head! != pin then fs := fs.push (finding ("parent:" ++ hashAnchor parents.head!) "cutover parent differs from public main pin")
  let cutRel ← str ea d "cut_dir"
  let claimed ← str ea d "cut_tree_sha256"
  require ea (isHexLower64 claimed && canonicalRel cutRel)
  let actual ← directoryHashes inp cutRel
  let expected ← projection inp
  let cutSha ← cutDigest inp cutRel
  if cutSha != claimed || actual != expected then fs := fs.push (finding "cut_digest" "packet cut differs from digest or independently projected source")
  let listing ← retaining fs (gitRead inp repo "tree_objects" #["ls-tree", "-r", "-z", "--full-tree", commit])
  let mut seen := #[]
  let some root := inp.evidence? | stop (inputMissing "--evidence" "packet required")
  for entry in listing.stdout.splitOn (String.singleton '\x00') do
    if entry.isEmpty then continue
    let parts := entry.splitOn "\t"
    require ea (parts.length == 2)
    let rel := parts[1]!
    require ea (canonicalRel rel && !seen.contains rel)
    seen := seen.push rel
    let bits := (parts[0]!.splitOn " ").toArray
    require ea (bits.size == 3)
    let anchor := if rel.contains '/' then rel else "commit/" ++ rel
    if !actual.any (fun (p, _) => p == rel) then
      fs := fs.push (finding ("tree_extra:" ++ anchor) "commit has an extra path")
    else if !(#["100644", "100755"].contains bits[0]!) || bits[1]! != "blob" then
      fs := fs.push (finding ("tree_bytes:" ++ anchor) "symlink, gitlink or unsupported tree mode")
    else
      let blob ← retaining fs (gitRead inp repo "blob_hash" #["hash-object", "--no-filters", "--", (root / cutRel / rel).toString])
      if trimStr blob.stdout != bits[2]! then fs := fs.push (finding ("tree_bytes:" ++ anchor) "commit blob differs from packet cut")
  for (rel, _) in actual do
    let anchor := if rel.contains '/' then rel else "commit/" ++ rel
    if !seen.contains rel then fs := fs.push (finding ("tree_missing:" ++ anchor) "commit is missing a cut path")
  return fs




def control : Control := {
  id := "B-18", family := "release", scope := "global"
  control := "cutover_commit", redWhen := "release input violates the owner-ruled invariant"
  upstream := "registered input nodes", release := "v1"
  note := "Offline tier-file control; external policy and evidence; bounded process reads only"
  edges := #[{
    id := "cutover_commit", fromPats := #["cut:I", "public-before", "policy", "evidence", "checker", "book:I"], toPat := "cutover"
    check := "cutover_commit", status := .built, order := 820 }]
  routes := #[{
    check := "cutover_commit", clean := "testdata/chain/B-18/clean"
    plant := "testdata/chain/B-18/plant-merge", target := "cutover", key := "parents" }]
  causes := #["not_commit", "parents", "parent", "tree_missing", "tree_extra", "tree_bytes", "cut_digest", "pin_malformed", "git_failed"]
  inputs := #["--policy:PUBLIC-CUT.toml", "--evidence:cutover", "--evidence:release/cut", "checker/book-I-include.txt", "**"]
  cores := #[("cutover_commit", .global core)]
  plants := #[
    { check := "cutover_commit", fixture := "testdata/chain/B-18/plant-repository-missing", target := "cutover", key := "input_missing:evidence/cutover/repo" },
    { check := "cutover_commit", fixture := "testdata/chain/B-18/plant-cut-missing", target := "cutover", key := "input_missing:evidence/release/cut" },
    { check := "cutover_commit", fixture := "testdata/chain/B-18/plant-included-missing", target := "cutover", key := "input_missing:README.md" },
    { check := "cutover_commit", fixture := "testdata/chain/B-18/plant-tree-missing", target := "cutover", key := "tree_missing:commit/MANIFEST.tsv" },
    { check := "cutover_commit", fixture := "testdata/chain/B-18/plant-tree-bytes", target := "cutover", key := "tree_bytes:commit/README.md" },
    { check := "cutover_commit", fixture := "testdata/chain/B-18/plant-tree-mode", target := "cutover", key := "tree_bytes:commit/README.md" },
    { check := "cutover_commit", fixture := "testdata/chain/B-18/plant-not-commit", target := "cutover", key := "not_commit:" ++ hashAnchor "main" },
    { check := "cutover_commit", fixture := "testdata/chain/B-18/plant-absent-object", target := "cutover", key := "not_commit:" ++ hashAnchor (String.ofList (List.replicate 40 'f')) },
    { check := "cutover_commit", fixture := "testdata/chain/B-18/plant-pin", target := "cutover", key := "pin_malformed" },
    { check := "cutover_commit", fixture := "testdata/chain/B-18/plant-wrong-parent", target := "cutover", key := "parent:" ++ hashAnchor "3529f1c30cfd6b97c5df8dc8e00cc6929b06d728" },
    { check := "cutover_commit", fixture := "testdata/chain/B-18/plant-extra", target := "cutover", key := "tree_extra:docs/private-notes.md" },
    { check := "cutover_commit", fixture := "testdata/chain/B-18/plant-cut-digest", target := "cutover", key := "cut_digest" },
    { check := "cutover_commit", fixture := "testdata/chain/B-18/plant-reordered", target := "cutover", key := "parents" },
    { check := "cutover_commit", fixture := "testdata/chain/B-18/plant-policy-missing", target := "cutover", key := "input_missing:policy/PUBLIC-CUT.toml" },
    { check := "cutover_commit", fixture := "testdata/chain/B-18/plant-evidence-missing", target := "cutover", key := "input_missing:evidence/cutover/cutover.toml" },
    { check := "cutover_commit", fixture := "testdata/chain/B-18/plant-policy-empty", target := "cutover", key := "input_empty:policy/PUBLIC-CUT.toml" },
    { check := "cutover_commit", fixture := "testdata/chain/B-18/plant-evidence-empty", target := "cutover", key := "input_empty:evidence/cutover/cutover.toml" },
    { check := "cutover_commit", fixture := "testdata/chain/B-18/plant-policy-malformed", target := "cutover", key := "input_malformed:policy/PUBLIC-CUT.toml" },
    { check := "cutover_commit", fixture := "testdata/chain/B-18/plant-evidence-malformed", target := "cutover", key := "input_malformed:evidence/cutover/cutover.toml" },
    { check := "cutover_commit", fixture := "testdata/chain/B-18/plant-policy-unreadable", target := "cutover", key := "input_unreadable:policy/PUBLIC-CUT.toml" },
    { check := "cutover_commit", fixture := "testdata/chain/B-18/plant-evidence-unreadable", target := "cutover", key := "input_unreadable:evidence/cutover/cutover.toml" },
    { check := "cutover_commit", fixture := "testdata/chain/B-18/plant-no-policy", target := "cutover", key := "input_missing:--policy" },
    { check := "cutover_commit", fixture := "testdata/chain/B-18/plant-no-evidence", target := "cutover", key := "input_missing:--evidence" },
  ]
}

end V1.Controls.B18

/-! ## Adapter -/
-- The frozen engine generates the adapter from control.cores.
