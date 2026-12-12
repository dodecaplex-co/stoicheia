import V1.Controls.B108
namespace V1.Controls.C29
open V1 V1.Chain V1.Controls V1.Controls.B45 V1.Controls.B108
/-! ## Core -/

-- TWIN of V1/Controls/B108.lean hasEmptyDirectory (private there; MERGE-RULES M6)
private partial def hasEmptyDirectory (dir : System.FilePath) : IO Bool := do
  let entries ← dir.readDir
  if entries.isEmpty then return true
  for entry in entries do
    if (← entry.path.symlinkMetadata).type == .dir then
      if ← hasEmptyDirectory entry.path then return true
  return false

/-- An installed fixture C-29 replays: `B108.installedFixture` without its root-`v1/` refusal (S5 review C-29 F3). That
    refusal is B-108's case binding (the frozen `treeSha256` omits a root `v1/`, so B-108 cannot certify such a case);
    C-29 binds no identity, it replays the fixture fresh, and a fixture holding a root `v1/` (B-19's
    `v1/V1/Stub.lean`, X06's `v1/book-I-include.txt`) is installed. Every other refusal stays. -/
def stagedFixture (root : System.FilePath) (rel : String) : IO (Option System.FilePath) := do
  if !relative rel || !rel.startsWith "testdata/chain/" then return none
  try
    let mut p ← IO.FS.realPath root
    for part in rel.splitOn "/" do
      p := p / part
      if (← p.symlinkMetadata).type != .dir then return none
    let entries ← walkTreeEntries p [] [] true
    if entries.any (·.2 != .file) then return none
    if entries.any (fun (f, _) => (f.splitOn "/").any
        (fun part => (defaultSkipDirs ++ [".control-work", ".DS_Store"]).contains part)) then return none
    if ← hasEmptyDirectory p then return none
    return some p
  catch _ => return none

/-- C-29's replay: TWIN of V1/Controls/B108.lean `replay` (MERGE-RULES M6), staging a fixture `stagedFixture` admits
    (S5 review C-29 F3; B-108's own replay keeps `installedFixture`). Same bounded steps, same unconditional cleanup. -/
def replay : ReplayAction := fun inp cid check target fixture => do
  if #["repair_red_green", "release_steps"].contains check then return { error := true }
  let some root ← checkerInstallRoot? | return { error := true }
  if ← inJudgedTree inp.tree root then return { error := true }
  let some src ← stagedFixture root fixture | return { error := true }
  let work := root / ".control-work" / "C-29"
  if ← pathsOverlapOrSame inp.tree work then return { error := true }
  removePathRec work
  try
    IO.FS.createDirAll work
    let staged := work / "case"
    IO.FS.createDirAll staged
    let script := work / "Replay.lean"
    IO.FS.writeFile script replayScript
    let limit ← resolveStepTimeoutMs "repair_replay" inp.timeoutMs? inp.stepTimeouts
    let copied ← runProcTimed "cp" #["-a", "--", src.toString ++ "/.", staged.toString] (some root) #[] (some limit)
    if copied.timedOut then return { timeout := true }
    if copied.exitCode != 0 then return { error := true, detail := copied.stderr }
    let cFile := work / "Replay.c"
    let compiled ← runProcTimed "lake" #["env", "lean", "-c", cFile.toString, script.toString] (some root) #[] (some limit)
    if compiled.timedOut then return { timeout := true }
    if compiled.exitCode != 0 then return { error := true, detail := compiled.stdout ++ compiled.stderr }
    let mut objects := #[]
    for rel in ← walkRegularFiles (root / ".lake/build/ir") [] [] do
      if rel.endsWith ".c.o.export" && #["Base", "Links", "Fidelity", "Verify", "V1"].any (fun n => rel.startsWith (n ++ "/") || rel == n ++ ".c.o.export") then
        objects := objects.push ((root / ".lake/build/ir" / rel).toString)
    let exe := work / "replay"
    let linked ← runProcTimed "lake" (#["env", "leanc", "-o", exe.toString, cFile.toString] ++ objects) (some root) #[] (some limit)
    if linked.timedOut then return { timeout := true }
    if linked.exitCode != 0 then return { error := true, detail := linked.stdout ++ linked.stderr }
    let r ← runProcTimed exe.toString #[cid, check, target, staged.toString, (work / "build").toString] (some root) #[] (some limit)
    if r.timedOut then return { timeout := true }
    let keys := splitNonEmptyLines r.stdout |>.filterMap (fun l => if l.startsWith "REPLAY-KEY\t" then some (String.ofList (l.toList.drop 11)) else none)
    -- S5 wave 2, C-29 hole 5: exit 124 is a timeout beside the keys the replay did emit; keep them.
    if r.exitCode == 124 then return { keys, timeout := true }
    if r.exitCode == 0 && (splitNonEmptyLines r.stdout).contains "REPLAY-PASS" then return {}
    if r.exitCode == 1 && !keys.isEmpty then return { keys }
    return { error := true, detail := r.stdout ++ r.stderr }
  catch _ => return { error := true }
  finally removePathRec work

/-- A step id as one key anchor (S5 wave 2, C-29 hole 1): literal when it is a single anchor C-29's keys may carry,
    else its hash. Never the owning control's id, a unit id, or text with `:` (which would split into several
    segments). -/
def stepAnchor (s : String) : String :=
  if !s.contains ':' && s != "C-29" && !isUnitId s && (anchorForm? s).isSome then s else hashAnchor s

/-- The installed control registry, validated as a whole (S5 wave 2, C-29 hole 4): its schema and one row per id, as
    the chain's own registry reader requires (`parseControlsToml`, which this file cannot import: it sits above the
    controls). A duplicate row could otherwise shadow the one C-29 replays. -/
def checkedRegistry : IO (Except Finding (Array Base.Value)) := do
  let a := "checker/chain/CONTROLS.toml"
  match ← registryRows with
  | .error f => return .error f
  | .ok rs =>
    match ← readInstalled "chain/CONTROLS.toml" with
    | .error f => return .error f
    | .ok s => return (do
        let v ← toml a s
        if valFieldStr? v "schema" != some "stoicheia.chain-controls/1" then
          throw (inputMalformed a "missing or unsupported registry schema")
        let mut ids : Array String := #[]
        for r in rs do
          let some id := valFieldStr? r "id" | throw (inputMalformed a "control without a string id")
          if id.isEmpty || ids.contains id then throw (inputMalformed a "empty or duplicate control id")
          if let some cv := valField? r "check" then
            if (valStr? cv).isNone then throw (inputMalformed a "control check must be a string")
          if let some rv := valField? r "route" then
            let some arr := valList? rv | throw (inputMalformed a "control route must be an array of tables")
            if arr.any (fun x => (valDict? x).isNone) then throw (inputMalformed a "control route entry must be a table")
          ids := ids.push id
        return rs)

/-- The manifest is an immutable packet input. Each done test is replayed freshly. -/
def coreWith (run : ReplayAction) (inp : CoreIn) : IO CoreOut := do
  let a := "policy/STEPS.toml"
  let stepsDoc ← match (← readPacket inp true "STEPS.toml") >>= toml a with | .error f => return CoreOut.ofFindings #[f] | .ok v => pure v
  let parsedSteps := do
    if (← str a stepsDoc "schema") != "stoicheia.chain-steps/1" then throw (inputMalformed a "wrong steps schema")
    let rs ← field a stepsDoc "step" >>= array a
    if rs.isEmpty then throw (inputEmpty a "empty steps")
    let mut ids := #[]
    for r in rs do
      let id ← str a r "id"
      let _ ← str a r "what"
      if ids.contains id || (valField? r "control").isSome == (valField? r "route").isSome then
        throw (inputMalformed a "duplicate id or ambiguous test")
      ids := ids.push id
    return rs
  let steps ← match parsedSteps with | .error f => return CoreOut.ofFindings #[f] | .ok v => pure v
  let ma := "evidence/release/MANIFEST-STEPS.tsv"
  let manifest ← match (← readPacket inp false "release/MANIFEST-STEPS.tsv") >>= fun s => tsv ma s #["step", "manifest_sha256"] with
    | .error f => return CoreOut.ofFindings #[f] | .ok v => pure v
  let manifestBytes ← readPacket inp false "release/MANIFEST.tsv"
  let manifestSha ← match manifestBytes with | .error f => return CoreOut.ofFindings #[f] | .ok s => pure (Base.Sha256.digest s.toUTF8)
  if manifest.any (fun r => !isHexLower64 r[1]! || r[1]! != manifestSha) ||
      (manifest.map (·[0]!)).toList.eraseDups.length != manifest.size then
    return CoreOut.ofFindings #[inputMalformed ma "manifest digest mismatch or duplicate step"]
  let reg ← match ← checkedRegistry with | .error f => return CoreOut.ofFindings #[f] | .ok v => pure v
  let some root ← checkerInstallRoot? | return CoreOut.ofFindings #[inputMissing "checker/install" "missing installation"]
  -- S5 wave 2, C-29 hole 6: the map is read as a declared input first (a symlink on its path, or an empty or non-UTF-8
  -- map, keeps its own cause), then parsed. (A map that is itself a symlink marks no installation at all.)
  match ← readInstalled "chain/LINKS.toml" with | .error f => return CoreOut.ofFindings #[f] | .ok _ => pure ()
  let specs ← match ← parseLinksToml (root / "chain/LINKS.toml") with
    | .error _ => return CoreOut.ofFindings #[inputMalformed "checker/chain/LINKS.toml" "invalid map"] | .ok v => pure v
  let mut fs := #[]
  let mut ts := #[]
  for row in manifest do
    let id := row[0]!
    if !(steps.any (fun s => valFieldStr? s "id" == some id)) then fs := fs.push (failure "test_unresolved" [stepAnchor id])
  for step in steps do
    let id := (valFieldStr? step "id").getD ""
    let ca := stepAnchor id
    if !(manifest.any (fun r => r[0]! == id)) then fs := fs.push (failure "not_in_manifest" [ca])
    let mut cid := ""
    let mut routes := #[]
    if let some controlId := valFieldStr? step "control" then
      cid := controlId
      let some registered := reg.find? (fun v => valFieldStr? v "id" == some controlId)
        | fs := fs.push (failure "test_unresolved" [ca]); continue
      routes := routesOf registered
      if routes.isEmpty then fs := fs.push (failure "test_absent" [ca]); continue
    else
      let some route := valField? step "route" | return { findings := fs.push (inputMalformed a "route not a table"), timeouts := ts }
      routes := #[route]
    let ra := if cid.isEmpty then a else "checker/chain/CONTROLS.toml"
    for route in routes do
      let parsed := do
        return (← str ra route "check", ← str ra route "clean_fixture", ← str ra route "plant_fixture",
          ← str ra route "expect_target", ← str ra route "expect_key")
      let (check, clean, plant, target, key) ← match parsed with | .error f => return { findings := fs.push f, timeouts := ts } | .ok v => pure v
      let some edge := specs.find? (fun e => e.check == check && e.status == .built)
        | fs := fs.push (failure "test_unresolved" [ca]); continue
      -- The concrete target must match its edge, and reach release (not just be a declared test). S5 review C-29 F1:
      -- for a route step as for a control step, the edge reaches release:v1 through the chain (`closure`), as the
      -- spec's "no built edge with that check reaches release:v1" says; a route step's edge need not target it.
      -- S5 wave 2, C-29 hole 2: the target is matched to the edge's node template (a unit template takes the unit the
      -- target names), never to the judged tree's units: a fixture's unit need not be one of this candidate's.
      let targetOk :=
        if nodeTemplateHasUnit edge.toPat then
          match targetUnit? target with
          | some tu => substUnitTemplate edge.toPat { num := 0, short := tu, json := default } == target
          | none => false
        else edge.toPat == target
      let pairs := specs.map fun e => (e.fromPats, e.toPat)
      let wired := edge.toPat == "release:v1" || (closure pairs #[edge.toPat]).contains "release:v1"
      if !targetOk || !wired then fs := fs.push (failure "unwired" [ca]); continue
      -- S5 review C-29 F3: `stagedFixture`, not B-108's `installedFixture` (which refuses a root `v1/`)
      if (← stagedFixture root clean).isNone || (← stagedFixture root plant).isNone then
        fs := fs.push (failure "fixture_absent" [ca]); continue
      let cleanResult ← run inp cid check target clean
      let plantResult ← run inp cid check target plant
      -- S5 wave 2, C-29 hole 5: a timeout never erases a result already established. The timeout is recorded beside
      -- the findings; a replay that finished is judged as before; one that timed out after emitting keys is still red
      -- (clean) or failed for a prerequisite (plant).
      if cleanResult.timeout || plantResult.timeout then
        ts := ts.push { step := "release_steps", msg := s!"step {id}" }
      if cleanResult.timeout then
        if !cleanResult.keys.isEmpty then fs := fs.push (failure "clean_red" [ca])
      else if !meets "green" cleanResult then fs := fs.push (failure "clean_red" [ca])
      -- S5 wave 2, C-29 hole 3: a plant that fails a prerequisite beside the expected key fails for the wrong reason,
      -- as the chain's own route check (`V1/Chain/Controls.lean`) and the registry harness judge it.
      if plantResult.timeout then
        if plantResult.keys.any isPrerequisiteFindingKey then fs := fs.push (failure "plant_wrong_key" [ca])
      else if meets "green" plantResult then fs := fs.push (failure "plant_green" [ca])
      else if plantResult.error || isPrerequisiteFindingKey key || plantResult.keys.any isPrerequisiteFindingKey ||
          !plantResult.keys.contains key then
        fs := fs.push (failure "plant_wrong_key" [ca])
  return { findings := fs, timeouts := ts }

def core (inp : CoreIn) : IO CoreOut := coreWith V1.Controls.C29.replay inp

def control : Control := metadata "C-29" "release_steps" 1140 #["checker", "policy", "release-inputs"] "release:v1"
  #["test_unresolved", "not_in_manifest", "test_absent", "unwired", "fixture_absent", "clean_red", "plant_green", "plant_wrong_key"]
  "test_unresolved:REL-CONTROLS"
  #[("plantgreen", "plant_green:S-quotation"), ("missing-step", "test_unresolved:S-scan"),
    ("missing", "input_missing:policy/STEPS.toml"), ("empty", "input_empty:policy/STEPS.toml"),
    ("malformed", "input_malformed:policy/STEPS.toml"), ("unreadable", "input_unreadable:policy/STEPS.toml"),
    ("reordered", "test_unresolved:REL-CONTROLS")]
  #["--policy:STEPS.toml", "--evidence:release/MANIFEST-STEPS.tsv", "--evidence:release/MANIFEST.tsv", "checker/chain/CONTROLS.toml", "checker/chain/LINKS.toml", "checker/testdata/chain/"] core
  "Frozen CLI has no --steps; this edge checks the packet MANIFEST-STEPS.tsv and freshly replays installed executable done tests. No card status counts."
end V1.Controls.C29
/-! ## Adapter -/
-- Tier file; replay is C-29's twin of B108's bounded staging adapter (`replay` above; S5 review C-29 F3).
