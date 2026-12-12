import V1.Controls.B18

namespace V1.Controls.B21
open V1 V1.Chain V1.Controls B06 B18

/-! ## Core -/

def core (inp : CoreIn) : IO CoreOut := finish do
  let pa := "policy/PUBLIC-CUT.toml"
  let ea := "evidence/public/before.toml"
  let p ← policyToml inp "PUBLIC-CUT.toml"
  let d ← evidenceToml inp "cutover/cutover.toml"
  let pin ← str pa p "public_main_pin"
  require pa (hex40 pin)
  let commit ← str "evidence/cutover/cutover.toml" d "commit"
  require "evidence/cutover/cutover.toml" (hex40 commit)
  let obs ← checked (readObservation ea (← checked (← readEvidence inp "public/before.toml")))
  let before ← match parseJsonStr obs.body.compress with | .ok b => pure b | .error _ => malformed ea
  let main ← str ea before "main"
  let repoName ← str ea before "repo"
  let complete ← bool ea before "complete"
  let count ← nat ea before "tag_count"
  let tags ← rows ea before "tag"
  require ea (hex40 main && repoName == "dodecaplex-co/stoicheia")
  -- S5 wave 2, B-21 hole 1: the repository is read inside B-21's declared `--evidence:cutover` node only, never from
  -- another evidence folder (`process/`, `release/`) that `cutover.toml` might name.
  let gitDir ← str "evidence/cutover/cutover.toml" d "git_dir"
  require "evidence/cutover/cutover.toml" (canonicalRel gitDir && gitDir.startsWith "cutover/")
  let repo ← repository inp d
  let listing ← gitRead inp repo "tag_refs" #["for-each-ref", "--format=%(refname)%09%(objectname)", "refs/tags/"]
  let mut actual := #[]
  for line in splitNonEmptyLines listing.stdout do
    let parts := line.splitOn "\t"
    require ea (parts.length == 2 && parts[0]!.startsWith "refs/tags/" && hex40 parts[1]!)
    actual := actual.push (String.ofList (parts[0]!.toList.drop 10), parts[1]!)
  let mut fs := #[]
  if !complete || count != tags.size || obs.repo != "public" || obs.status != 200 ||
      obs.request != "GET /repos/dodecaplex-co/stoicheia/git/refs/tags" then
    fs := fs.push (finding "snapshot_incomplete" "complete public tag observation required")
  if main != pin then fs := fs.push (finding "main_moved" "observed main differs from approved pin")
  let mut names := #[]
  for row in tags do
    let name ← str ea row "name"
    let target ← str ea row "target"
    let peeled ← str ea row "peeled"
    require ea (!name.isEmpty && !name.startsWith "-" && !(name.toList.any Char.isWhitespace) &&
      !names.contains name && hex40 target && hex40 peeled)
    names := names.push name
    let key := hashAnchor name
    match actual.find? (fun (n, _) => n == name) with
    | none => fs := fs.push (finding ("tag_absent:" ++ key) s!"old tag {name} absent")
    | some (_, object) =>
      let resolved ← retaining fs (gitRead inp repo "tag_peel" #["rev-parse", "--verify", "refs/tags/" ++ name ++ "^{commit}"])
      if object != target || trimStr resolved.stdout != peeled then
        fs := fs.push (finding ("tag_moved:" ++ key) s!"old tag {name} target or peeled commit moved")
      let ancestor ← retaining fs (gitRead inp repo "tag_ancestor" #["merge-base", "--is-ancestor", peeled, commit] true)
      if ancestor.exitCode == 1 then fs := fs.push (finding ("not_ancestor:" ++ key) s!"old tag {name} not in cutover ancestry")
  for (name, _) in actual do
    if !names.contains name && !tagNameOk name then fs := fs.push (finding ("tag_unlisted:" ++ hashAnchor name) s!"unlisted old tag {name}")
  return fs




def control : Control := {
  id := "B-21", family := "release", scope := "global"
  control := "cutover_tags", redWhen := "release input violates the owner-ruled invariant"
  upstream := "registered input nodes", release := "v1"
  note := "Offline tier-file control; external policy and evidence; bounded process reads only"
  edges := #[{
    id := "cutover_tags", fromPats := #["cutover", "public-before", "policy", "evidence"], toPat := "release:v1"
    check := "cutover_tags", status := .built, order := 840 }]
  routes := #[{
    check := "cutover_tags", clean := "testdata/chain/B-21/clean"
    plant := "testdata/chain/B-21/plant-orphan", target := "release:v1", key := "not_ancestor:" ++ hashAnchor "v0.1" }]
  causes := #["tag_absent", "tag_moved", "not_ancestor", "tag_unlisted", "snapshot_incomplete", "main_moved", "git_failed"]
  inputs := #["--policy:PUBLIC-CUT.toml", "--evidence:cutover", "--evidence:public/before.toml"]
  cores := #[("cutover_tags", .global core)]
  plants := #[
    { check := "cutover_tags", fixture := "testdata/chain/B-21/plant-cutover-missing", target := "release:v1", key := "input_missing:evidence/cutover/cutover.toml" },
    { check := "cutover_tags", fixture := "testdata/chain/B-21/plant-repository-missing", target := "release:v1", key := "input_missing:evidence/cutover/repo" },
    { check := "cutover_tags", fixture := "testdata/chain/B-21/plant-moved", target := "release:v1", key := "tag_moved:" ++ hashAnchor "v0.2" },
    { check := "cutover_tags", fixture := "testdata/chain/B-21/plant-absent", target := "release:v1", key := "tag_absent:" ++ hashAnchor "v0.1" },
    { check := "cutover_tags", fixture := "testdata/chain/B-21/plant-unlisted", target := "release:v1", key := "tag_unlisted:" ++ hashAnchor "extra-tag" },
    { check := "cutover_tags", fixture := "testdata/chain/B-21/plant-incomplete", target := "release:v1", key := "snapshot_incomplete" },
    { check := "cutover_tags", fixture := "testdata/chain/B-21/plant-main", target := "release:v1", key := "main_moved" },
    { check := "cutover_tags", fixture := "testdata/chain/B-21/plant-reordered", target := "release:v1", key := "not_ancestor:" ++ hashAnchor "v0.1" },
    { check := "cutover_tags", fixture := "testdata/chain/B-21/plant-policy-missing", target := "release:v1", key := "input_missing:policy/PUBLIC-CUT.toml" },
    { check := "cutover_tags", fixture := "testdata/chain/B-21/plant-evidence-missing", target := "release:v1", key := "input_missing:evidence/public/before.toml" },
    { check := "cutover_tags", fixture := "testdata/chain/B-21/plant-policy-empty", target := "release:v1", key := "input_empty:policy/PUBLIC-CUT.toml" },
    { check := "cutover_tags", fixture := "testdata/chain/B-21/plant-evidence-empty", target := "release:v1", key := "input_empty:evidence/public/before.toml" },
    { check := "cutover_tags", fixture := "testdata/chain/B-21/plant-policy-malformed", target := "release:v1", key := "input_malformed:policy/PUBLIC-CUT.toml" },
    { check := "cutover_tags", fixture := "testdata/chain/B-21/plant-evidence-malformed", target := "release:v1", key := "input_malformed:evidence/public/before.toml" },
    { check := "cutover_tags", fixture := "testdata/chain/B-21/plant-policy-unreadable", target := "release:v1", key := "input_unreadable:policy/PUBLIC-CUT.toml" },
    { check := "cutover_tags", fixture := "testdata/chain/B-21/plant-evidence-unreadable", target := "release:v1", key := "input_unreadable:evidence/public/before.toml" },
    { check := "cutover_tags", fixture := "testdata/chain/B-21/plant-no-policy", target := "release:v1", key := "input_missing:--policy" },
    { check := "cutover_tags", fixture := "testdata/chain/B-21/plant-no-evidence", target := "release:v1", key := "input_missing:--evidence" },
  ]
}

end V1.Controls.B21

/-! ## Adapter -/
-- The frozen engine generates the adapter from control.cores.
