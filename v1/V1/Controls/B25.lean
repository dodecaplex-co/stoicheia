import V1.Controls.B18

namespace V1.Controls.B25
open V1 V1.Chain V1.Controls B06 B18

/-! ## Core -/

def core (inp : CoreIn) : IO CoreOut := finish do
  let pa := "policy/PUBLIC-CUT.toml"
  let ea := "evidence/cutover/cutover.toml"
  let p ← policyToml inp "PUBLIC-CUT.toml"
  for k in #["source_commit", "source_tree_sha256", "source_authority"] do
    if (valField? p k).isSome && (valFieldStr? p k).isNone then malformed pa
  -- R603.12/13: until P5 names the re-stamp commit this is a real red, not a skip.
  let commit := (valFieldStr? p "source_commit").getD ""
  let digest := (valFieldStr? p "source_tree_sha256").getD ""
  let authority := (valFieldStr? p "source_authority").getD ""
  if commit.isEmpty || digest.isEmpty || (trimStr authority).isEmpty then
    return #[finding "pin_unidentified" "P5 has not named the immutable re-stamp pin"]
  if !hex40 commit then return #[finding ("pin_not_immutable:" ++ hashAnchor commit) "source pin must be a full lowercase commit id"]
  require pa (isHexLower64 digest)
  let d ← evidenceToml inp "cutover/cutover.toml"
  let projected ← str ea d "source_commit"
  let projectedHash ← str ea d "source_tree_sha256"
  require ea (hex40 projected && isHexLower64 projectedHash)
  -- Establish the projection's source identity before inspecting the pinned source's bytes.
  -- A record naming a different source cannot establish provenance for this checkout.
  if projected != commit || projectedHash != digest then
    return #[finding ("projected_from:" ++ hashAnchor (if projected != commit then projected else projectedHash)) "projection names another source pin"]
  let mut fs := #[]
  if digest != (← pinDigest inp.tree inp.fixtureMode) then fs := fs.push (finding "tree_differs" "source bytes differ from approved pin")
  if inp.units.isEmpty || (!inp.fixtureMode && inp.units.size != 48) then
    stop (inputMalformed "units/units.json" "pin requires all 48 Book I records")
  let mut stamps := #[]
  for u in inp.units do
    let rel := s!"review/I/{pad2 u.num}.toml"
    let doc ← checked (parseTomlStrict rel (← treeText inp rel))
    let restamp := (valField? doc "review" >>= (fun x => valFieldStr? x "restamp")).getD ""
    if (trimStr restamp).isEmpty then fs := fs.push (finding "pin_not_restamped" s!"missing [review].restamp: {rel}")
    else stamps := stamps.push restamp
  if (stamps.toList.eraseDups).length != 1 then fs := fs.push (finding "pin_not_restamped" "all records must name one sign-off")
  -- Inspect a checkout only through bounded reads. Exported snapshots need no .git. A `.git` symlink (dangling or
  -- not) is seen without following it, so it is refused rather than read as absent (S5 wave 2, B-25 F2).
  if (← isSymlinkPath (inp.tree / ".git")) || (← (inp.tree / ".git").pathExists) then
    let gitDir := inp.tree / ".git"
    if !(← isPathDir gitDir) || (← isSymlinkPath gitDir) then stop (inputUnreadable ".git/HEAD" "indirect checkout refused")
    -- B18's bare `.git` anchor has no anchor form: its findings are re-anchored at `.git/HEAD` (S5 wave 2, B-25 F1).
    let checkedRepo : Except CoreOut Unit ← (validateRepository gitDir ".git").run
    match checkedRepo with
    | .ok _ => pure ()
    | .error out =>
      throw { out with findings := out.findings.map fun f =>
        if f.key == "input_unreadable:.git" then { f with key := "input_unreadable:.git/HEAD" } else f }
    let head ← retaining fs (gitRead inp gitDir "source_head" #["rev-parse", "--verify", "HEAD"])
    if trimStr head.stdout != commit then fs := fs.push (finding ("head_differs:" ++ hashAnchor (trimStr head.stdout)) "checkout HEAD differs from pin")
    let status ← retaining fs (gitRead inp gitDir "source_status" #["--work-tree", inp.tree.toString, "status", "--porcelain", "--untracked-files=all"])
    if !status.stdout.isEmpty then fs := fs.push (finding "worktree_dirty" "pinned checkout has edits or untracked files")
  return fs




def control : Control := {
  id := "B-25", family := "release", scope := "global"
  control := "cut_source_pin", redWhen := "release input violates the owner-ruled invariant"
  upstream := "registered input nodes", release := "v1"
  note := "Offline tier-file control; external policy and evidence; bounded process reads only"
  edges := #[{
    id := "cut_source_pin", fromPats := #["book:I", "policy", "evidence", "text:u", "proof:u", "page:u", "record:u", "commentary:u", "index", "foundations", "bookzero", "companions", "facts", "certificate", "graph", "overlaps", "axioms-doc", "figures:u", "public-docs", "checker"], toPat := "cut:I"
    check := "cut_source_pin", status := .built, order := 850 }]
  routes := #[{
    check := "cut_source_pin", clean := "testdata/chain/B-25/clean"
    plant := "testdata/chain/B-25/plant-branch", target := "cut:I", key := "pin_not_immutable:" ++ hashAnchor "main" }]
  causes := #["pin_unidentified", "pin_not_immutable", "tree_differs", "head_differs", "worktree_dirty", "projected_from", "pin_not_restamped", "git_failed"]
  inputs := #["--policy:PUBLIC-CUT.toml", "--evidence:cutover/cutover.toml", "**", "review/I/NN.toml"]
  cores := #[("cut_source_pin", .global core)]
  plants := #[
    { check := "cut_source_pin", fixture := "testdata/chain/B-25/plant-record-missing", target := "cut:I", key := "input_missing:review/I/01.toml" },
    { check := "cut_source_pin", fixture := "testdata/chain/B-25/plant-advanced", target := "cut:I", key := "projected_from:" ++ hashAnchor (String.ofList (List.replicate 64 'f')) },
    { check := "cut_source_pin", fixture := "testdata/chain/B-25/plant-edited", target := "cut:I", key := "tree_differs" },
    { check := "cut_source_pin", fixture := "testdata/chain/B-25/plant-unpinned", target := "cut:I", key := "pin_unidentified" },
    { check := "cut_source_pin", fixture := "testdata/chain/B-25/plant-before-restamp", target := "cut:I", key := "pin_not_restamped" },
    { check := "cut_source_pin", fixture := "testdata/chain/B-25/plant-reordered", target := "cut:I", key := "pin_not_immutable:" ++ hashAnchor "main" },
    { check := "cut_source_pin", fixture := "testdata/chain/B-25/plant-policy-missing", target := "cut:I", key := "input_missing:policy/PUBLIC-CUT.toml" },
    { check := "cut_source_pin", fixture := "testdata/chain/B-25/plant-evidence-missing", target := "cut:I", key := "input_missing:evidence/cutover/cutover.toml" },
    { check := "cut_source_pin", fixture := "testdata/chain/B-25/plant-policy-empty", target := "cut:I", key := "input_empty:policy/PUBLIC-CUT.toml" },
    { check := "cut_source_pin", fixture := "testdata/chain/B-25/plant-evidence-empty", target := "cut:I", key := "input_empty:evidence/cutover/cutover.toml" },
    { check := "cut_source_pin", fixture := "testdata/chain/B-25/plant-policy-malformed", target := "cut:I", key := "input_malformed:policy/PUBLIC-CUT.toml" },
    { check := "cut_source_pin", fixture := "testdata/chain/B-25/plant-evidence-malformed", target := "cut:I", key := "input_malformed:evidence/cutover/cutover.toml" },
    { check := "cut_source_pin", fixture := "testdata/chain/B-25/plant-policy-unreadable", target := "cut:I", key := "input_unreadable:policy/PUBLIC-CUT.toml" },
    { check := "cut_source_pin", fixture := "testdata/chain/B-25/plant-evidence-unreadable", target := "cut:I", key := "input_unreadable:evidence/cutover/cutover.toml" },
    { check := "cut_source_pin", fixture := "testdata/chain/B-25/plant-no-policy", target := "cut:I", key := "input_missing:--policy" },
    { check := "cut_source_pin", fixture := "testdata/chain/B-25/plant-no-evidence", target := "cut:I", key := "input_missing:--evidence" },
  ]
}

end V1.Controls.B25

/-! ## Adapter -/
-- The frozen engine generates the adapter from control.cores.
