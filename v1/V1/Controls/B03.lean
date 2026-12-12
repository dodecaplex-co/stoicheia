import V1.Controls.B06

namespace V1.Controls.B03
open V1 V1.Chain V1.Controls B06

/-! ## Core -/

/-- An installed registry file, fail closed by its own cause (S5 wave 2, B-03 hole 3): absent is
    `input_missing:checker/<rel>`; a symlink, FIFO or other non-regular entry on its path is `input_unreadable`, refused
    before the file is opened (a FIFO would block the read). -/
def installedToml (rel : String) : CheckM Base.Value := do
  let some root ← checkerInstallRoot? | stop (inputMissing "checker/install" "no installed checker")
  let a := "checker/" ++ rel
  let action : IO (Except Finding String) := do
    let parts := (rel.splitOn "/").toArray
    let mut p := root
    for i in [:parts.size] do
      p := p / parts[i]!
      let m ← try p.symlinkMetadata catch e =>
        match e with
        | .noFileOrDirectory .. => return .error (inputMissing a "installed registry absent")
        | _ => return .error (inputUnreadable a "installed registry path unreadable")
      if m.type == .symlink || (i + 1 < parts.size && m.type != .dir) || (i + 1 == parts.size && m.type != .file) then
        return .error (inputUnreadable a "installed registry is a symlink or not a regular file")
    match ← readUtf8File p with
    | .ok t => return .ok t
    | .error _ => return .error (inputUnreadable a "installed registry unavailable")
  let txt ← checked (← action)
  if txt.isEmpty then stop (inputEmpty a "installed registry empty")
  checked (parseTomlStrict a txt)

def core (inp : CoreIn) : IO CoreOut := finish do
  let pa := "policy/RELEASE.toml"
  let ca := "policy/RELEASE-CONDITIONS.toml"
  let ea := "evidence/release/issues.toml"
  let p ← policyToml inp "RELEASE.toml"
  let c ← policyToml inp "RELEASE-CONDITIONS.toml"
  let repo ← str pa p "repo"
  let label ← str pa p "label"
  let applicable ← strings pa p "applicable_scopes"
  let scopes ← strings pa p "scopes"
  require pa (repo == "dodecaplex-co/stoicheia" && label == "blocks-release" &&
    applicable == #["book-I", "foundations", "line", "front-matter"] && unique scopes &&
    (applicable ++ #["book-II", "book-III"]).all scopes.contains)
  let conditions ← rows ca c "condition"
  let obs ← checked (readObservation ea (← checked (← readEvidence inp "release/issues.toml")))
  let d ← match parseJsonStr obs.body.compress with | .ok d => pure d | .error _ => malformed ea
  let issues ← rows ea d "issue"
  let total ← nat ea d "total_count"
  let complete ← bool ea d "complete"
  let query ← str ea d "query"
  let dr ← str ea d "repo"
  let digest ← str ea d "tree_sha256"
  require ea (isHexLower64 digest)
  let expectedRequest := "GET /repos/" ++ repo ++ "/issues?state=all&per_page=100"
  let mut fs := #[]
  if !complete || issues.size != total || query != expectedRequest || obs.request != query || obs.status != 200 then
    fs := fs.push (finding "snapshot_incomplete" "snapshot must cover all states, all issues, and every page")
  if obs.repo != "public" || dr != repo || digest != (← pinDigest inp.tree inp.fixtureMode) then
    fs := fs.push (finding "snapshot_stale" "snapshot repository or candidate digest differs")
  let registry ← installedToml "chain/CONTROLS.toml"
  let links ← installedToml "chain/LINKS.toml"
  let controls ← rows "checker/chain/CONTROLS.toml" registry "control"
  let edges ← rows "checker/chain/LINKS.toml" links "edge"
  let mut conditionIds := #[]
  let mut conditionIssues := #[]
  for row in conditions do
    let id ← str ca row "id"
    let num ← nat ca row "issue"
    let what ← str ca row "what"
    require ca (!id.isEmpty && num > 0 && !(trimStr what).isEmpty)
    if conditionIds.contains id then malformed ca
    conditionIds := conditionIds.push id
    conditionIssues := conditionIssues.push num
  let mut seenNumbers := #[]
  for row in issues do
    let num ← nat ea row "number"
    let state ← str ea row "state"
    let labels ← strings ea row "labels"
    let affected ← strings ea row "affected"
    let ids ← strings ea row "conditions"
    require ea (num > 0 && !seenNumbers.contains num && #["open", "closed"].contains state && unique labels && unique ids && unique affected)
    seenNumbers := seenNumbers.push num
    -- Issue identity is a name, never a numeric position.
    let anchor := "Issue" ++ toString num
    let labelled := labels.contains label
    if labelled && (affected.isEmpty || affected.any (fun s => s == "unknown" || !scopes.contains s)) then
      fs := fs.push (finding ("scope_unknown:" ++ anchor) "labelled issue has unknown scope")
    if state == "open" && labelled && affected.any applicable.contains then
      fs := fs.push (finding ("open_blocking:" ++ anchor) "open applicable blocks-release issue")
    -- S5 wave 2, B-03 hole 1: a condition counts only for the issue it is registered for, never another's.
    for id in ids do
      if !(conditionIds.zip conditionIssues).contains (id, num) then
        fs := fs.push (finding ("condition_orphan:" ++ anchor) s!"condition {id} is not registered for issue {num}")
    -- Every condition the register holds for this issue must remain in this snapshot's list for it, even when
    -- resolved. (One snapshot against the policy register: removing a register row is an act on owner policy.)
    for row in conditions do
      if (← nat ca row "issue") == num && !ids.contains (← str ca row "id") then
        fs := fs.push (finding ("condition_orphan:" ++ anchor) "snapshot omitted registered condition")
  for row in conditions do
    let id ← str ca row "id"
    let num ← nat ca row "issue"
    let resolution ← str ca row "resolution"
    let issue? := issues.find? (fun x => valField? x "number" |>.map (fun v => Base.Value.eq v (.int num)) |>.getD false)
    let active := issue?.any (fun x => valFieldStr? x "state" == some "open" &&
      ((valField? x "labels" >>= valList?).getD #[]).any (fun v => valStr? v == some label))
    let anchor := hashAnchor id
    if issue?.isNone then fs := fs.push (finding "snapshot_incomplete" s!"condition issue {num} absent from snapshot")
    if !active && resolution.isEmpty then
      fs := fs.push (finding ("condition_dropped:" ++ anchor) s!"condition {id} remains unresolved")
    if !resolution.isEmpty then
      if resolution.startsWith "control:" then
        let cid := String.ofList (resolution.toList.drop 8)
        let registered := controls.any (fun r => valFieldStr? r "id" == some cid)
        -- The control's registered checks must all be backed by built edges. Never use a candidate registry.
        let matched := controls.filter (fun r => valFieldStr? r "id" == some cid)
        let mut checks := #[]
        for r in matched do
          if let some check := valFieldStr? r "check" then checks := checks.push check
          if let some rs := valField? r "route" >>= valList? then
            for rr in rs do
              if let some check := valFieldStr? rr "check" then checks := checks.push check
        if !registered || checks.isEmpty || !checks.all (fun check => edges.any (fun e =>
            valFieldStr? e "check" == some check && valFieldStr? e "status" == some "built")) then
          fs := fs.push (finding ("condition_unresolvable:" ++ anchor) s!"{resolution} has no complete built route")
      else
        let parts := (String.ofList (resolution.toList.drop 7)).splitOn "."
        let validOwner := resolution.startsWith "owner:R" && parts.length == 2 &&
          !(parts[0]!).isEmpty && (parts[0]!).toList.all Char.isDigit &&
          !(parts[1]!).isEmpty && (parts[1]!).toList.all Char.isDigit
        if !validOwner then fs := fs.push (finding ("condition_unresolvable:" ++ anchor) s!"invalid resolution {resolution}")
  return fs




def control : Control := {
  id := "B-03", family := "release", scope := "global"
  control := "release_issues", redWhen := "release input violates the owner-ruled invariant"
  upstream := "registered input nodes", release := "v1"
  note := "Offline tier-file control; external policy and evidence; bounded process reads only"
  edges := #[{
    id := "release_issues", fromPats := #["release-inputs", "book:I", "policy", "checker", "evidence"], toPat := "release:v1"
    check := "release_issues", status := .built, order := 800 }]
  routes := #[{
    check := "release_issues", clean := "testdata/chain/B-03/clean"
    plant := "testdata/chain/B-03/plant-open", target := "release:v1", key := "open_blocking:Issue273" }]
  causes := #["open_blocking", "scope_unknown", "snapshot_incomplete", "snapshot_stale", "condition_dropped", "condition_unresolvable", "condition_orphan"]
  inputs := #["--policy:RELEASE.toml", "--policy:RELEASE-CONDITIONS.toml", "--evidence:release/issues.toml", "checker/chain/CONTROLS.toml", "checker/chain/LINKS.toml", "**"]
  cores := #[("release_issues", .global core)]
  plants := #[
    { check := "release_issues", fixture := "testdata/chain/B-03/plant-conditions-missing", target := "release:v1", key := "input_missing:policy/RELEASE-CONDITIONS.toml" },
    { check := "release_issues", fixture := "testdata/chain/B-03/plant-unknown", target := "release:v1", key := "scope_unknown:Issue273" },
    { check := "release_issues", fixture := "testdata/chain/B-03/plant-incomplete", target := "release:v1", key := "snapshot_incomplete" },
    { check := "release_issues", fixture := "testdata/chain/B-03/plant-dropped", target := "release:v1", key := "condition_dropped:" ++ hashAnchor "C-11" },
    { check := "release_issues", fixture := "testdata/chain/B-03/plant-unresolvable", target := "release:v1", key := "condition_unresolvable:" ++ hashAnchor "C-11" },
    { check := "release_issues", fixture := "testdata/chain/B-03/plant-orphan", target := "release:v1", key := "condition_orphan:Issue11" },
    { check := "release_issues", fixture := "testdata/chain/B-03/plant-stale", target := "release:v1", key := "snapshot_stale" },
    { check := "release_issues", fixture := "testdata/chain/B-03/plant-query", target := "release:v1", key := "snapshot_incomplete" },
    { check := "release_issues", fixture := "testdata/chain/B-03/plant-reordered", target := "release:v1", key := "open_blocking:Issue273" },
    { check := "release_issues", fixture := "testdata/chain/B-03/plant-policy-missing", target := "release:v1", key := "input_missing:policy/RELEASE.toml" },
    { check := "release_issues", fixture := "testdata/chain/B-03/plant-evidence-missing", target := "release:v1", key := "input_missing:evidence/release/issues.toml" },
    { check := "release_issues", fixture := "testdata/chain/B-03/plant-policy-empty", target := "release:v1", key := "input_empty:policy/RELEASE.toml" },
    { check := "release_issues", fixture := "testdata/chain/B-03/plant-evidence-empty", target := "release:v1", key := "input_empty:evidence/release/issues.toml" },
    { check := "release_issues", fixture := "testdata/chain/B-03/plant-policy-malformed", target := "release:v1", key := "input_malformed:policy/RELEASE.toml" },
    { check := "release_issues", fixture := "testdata/chain/B-03/plant-evidence-malformed", target := "release:v1", key := "input_malformed:evidence/release/issues.toml" },
    { check := "release_issues", fixture := "testdata/chain/B-03/plant-policy-unreadable", target := "release:v1", key := "input_unreadable:policy/RELEASE.toml" },
    { check := "release_issues", fixture := "testdata/chain/B-03/plant-evidence-unreadable", target := "release:v1", key := "input_unreadable:evidence/release/issues.toml" },
    { check := "release_issues", fixture := "testdata/chain/B-03/plant-no-policy", target := "release:v1", key := "input_missing:--policy" },
    { check := "release_issues", fixture := "testdata/chain/B-03/plant-no-evidence", target := "release:v1", key := "input_missing:--evidence" },
  ]
}

end V1.Controls.B03

/-! ## Adapter -/
-- The frozen engine generates the adapter from control.cores.
