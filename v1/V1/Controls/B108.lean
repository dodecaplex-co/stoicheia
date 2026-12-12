import V1.Controls.B45
namespace V1.Controls.B108
open V1 V1.Chain V1.Controls V1.Controls.B45
/-! ## Core -/
structure Replay where
  keys : Array String := #[]
  error : Bool := false
  timeout : Bool := false
  detail : String := ""
  deriving Inhabited
abbrev ReplayAction := CoreIn → String → String → String → String → IO Replay

def meets (expect : String) (r : Replay) : Bool :=
  !r.error && !r.timeout && if expect == "green" then r.keys.isEmpty
    else expect.startsWith "red:" && r.keys.contains (String.ofList (expect.toList.drop 4))

/-- A legacy finding may itself contain a comma. Ambiguous recorded lists are
    conservatively treated as already meeting the expectation, never as a repair. -/
def baseMeets (expect outcome : String) : Bool :=
  if expect == "green" then outcome == "green"
  else expect.startsWith "red:" && outcome.startsWith "red:" &&
    containsSub ("," ++ String.ofList (outcome.toList.drop 4) ++ ",")
      ("," ++ String.ofList (expect.toList.drop 4) ++ ",")

private partial def hasEmptyDirectory (dir : System.FilePath) : IO Bool := do
  let entries ← dir.readDir
  if entries.isEmpty then return true
  for entry in entries do
    if (← entry.path.symlinkMetadata).type == .dir then
      if ← hasEmptyDirectory entry.path then return true
  return false

def installedFixture (root : System.FilePath) (rel : String) : IO (Option System.FilePath) := do
  if !relative rel || !rel.startsWith "testdata/chain/" then return none
  let p := root / rel
  if !(← isPathDir p) || (← isSymlinkPath p) then return none
  try
    let entries ← walkTreeEntries p [] [] true
    if entries.any (·.2 != .file) then return none
    -- The frozen treeSha256 omits these entries. Refuse, rather than certify,
    -- any fixture whose complete identity that API cannot bind.
    if entries.any (fun (f, _) => f.startsWith "v1/" || (f.splitOn "/").any
        (fun part => (defaultSkipDirs ++ [".control-work", ".DS_Store"]).contains part)) then return none
    if ← hasEmptyDirectory p then return none
    return some p
  catch _ => return none

/-- The current checker digest `no_code_change` compares with `base_checker_sha256`: the `checker` node's own
    `checker:v1_sha256` (`computeCheckerDigest`; INTERFACE part 9, spec part 3): the running checker's Lean sources,
    `chain/CONTROLS.toml` and `chain/LINKS.toml`. `testdata/` and the work folders (`.control-work`, where `replay`
    stages a case, included) are not code, so adding or deleting a fixture never reads as a code change. -/
def checkerSha : IO (Except Finding String) := do
  let some root ← checkerInstallRoot? | return .error (inputMissing "checker/install" "missing installed checker")
  let d ← computeCheckerDigest root
  if d == "absent" then return .error (inputMissing "checker/install" "installed checker holds no Lean sources")
  return .ok d

def registryRows : IO (Except Finding (Array Base.Value)) := do
  return (← readInstalled "chain/CONTROLS.toml") >>= fun s => do
    let v ← toml "checker/chain/CONTROLS.toml" s
    let rs ← field "checker/chain/CONTROLS.toml" v "control" >>= array "checker/chain/CONTROLS.toml"
    if rs.isEmpty then throw (inputEmpty "checker/chain/CONTROLS.toml" "no controls")
    return rs

def routesOf (v : Base.Value) : Array Base.Value :=
  if (valFieldStr? v "check").isSome then #[v] else ((valField? v "route") >>= valList?).getD #[]

def coreWith (run : ReplayAction) (inp : CoreIn) : IO CoreOut := do
  let a := "evidence/process/repairs.toml"
  let cardsDoc ← match (← readPacket inp false "process/cards.toml") >>= toml "evidence/process/cards.toml" with
    | .error f => return CoreOut.ofFindings #[f] | .ok v => pure v
  let repairsDoc ← match (← readPacket inp false "process/repairs.toml") >>= toml a with
    | .error f => return CoreOut.ofFindings #[f] | .ok v => pure v
  let cards ← match field "evidence/process/cards.toml" cardsDoc "card" >>= array "evidence/process/cards.toml" with
    | .error f => return CoreOut.ofFindings #[f] | .ok v => pure v
  let repairs ← match field a repairsDoc "repair" >>= array a with | .error f => return CoreOut.ofFindings #[f] | .ok v => pure v
  let reg ← match ← registryRows with | .error f => return CoreOut.ofFindings #[f] | .ok v => pure v
  let current ← match ← checkerSha with | .error f => return CoreOut.ofFindings #[f] | .ok v => pure v
  let some root ← checkerInstallRoot? | return CoreOut.ofFindings #[inputMissing "checker/install" "missing installation"]
  let mut fs := #[]
  let mut ts := #[]
  let mut fixed := #[]
  let mut seen := #[]
  for row in repairs do
    let parsed := do
      let id ← str a row "id"
      let cid ← str a row "control"
      let check ← str a row "check"
      let fixture ← str a row "case"
      let sha ← field a row "case_sha256" >>= digest a
      let expect ← str a row "expect"
      if expect != "green" && (!expect.startsWith "red:" || expect.length <= 4) then
        throw (inputMalformed a "invalid repair expectation")
      let baseSha ← field a row "base_checker_sha256" >>= digest a
      let baseOutcome ← str a row "base_outcome"
      let baseExpect ← str a row "base_expect"
      let log ← str a row "base_log"
      let clean ← str a row "clean_case"
      return (id, cid, check, fixture, sha, expect, baseSha, baseOutcome, baseExpect, log, clean)
    let (id, cid, check, fixture, sha, expect, baseSha, baseOutcome, baseExpect, log, clean) ← match parsed with
      | .error f => return { findings := fs.push f, timeouts := ts } | .ok v => pure v
    if seen.contains id then return { findings := fs.push (inputMalformed a "duplicate repair"), timeouts := ts }
    seen := seen.push id
    fixed := fixed.push cid
    let ca := identityAnchor id
    let some registered := reg.find? (fun v => valFieldStr? v "id" == some cid)
      | fs := fs.push (failure "expect_changed" [ca]); continue
    let some route := (routesOf registered).find? (fun v => valFieldStr? v "check" == some check)
      | fs := fs.push (failure "expect_changed" [ca]); continue
    let routeKey := (valFieldStr? route "expect_key").getD ""
    let target := (valFieldStr? route "expect_target").getD ""
    let registeredClean := (valFieldStr? route "clean_fixture").getD ""
    let registeredPlant := (valFieldStr? route "plant_fixture").getD ""
    let mut changed := false
    if expect != baseExpect || (expect != "green" && expect != "red:" ++ routeKey) ||
        (fixture == registeredPlant && expect == "green") then
      changed := true
      if let some contract := valField? row "contract_change" then
        let ruling := (valFieldStr? contract "ruling").getD ""
        if ruling.startsWith "R" && ruling.toList.any Char.isDigit &&
            valFieldStr? contract "old_expect" == some baseExpect && valFieldStr? contract "new_expect" == some expect then changed := false
    if changed then fs := fs.push (failure "expect_changed" [ca])
    if baseSha == current then fs := fs.push (failure "no_code_change" [ca])
    let baseKeys := if baseOutcome.startsWith "red:" then (String.ofList (baseOutcome.toList.drop 4)).splitOn "," |>.toArray else #[]
    if (baseOutcome != "green" && !baseOutcome.startsWith "red:") || baseKeys.any String.isEmpty then
      return { findings := fs.push (inputMalformed a "invalid base outcome"), timeouts := ts }
    if baseMeets expect baseOutcome then fs := fs.push (failure "base_not_red" [ca])
    match ← packetRef inp log "@" with
    | .error _ => fs := fs.push (failure "base_log" [ca])
    | .ok txt =>
      if !(parseJsonStr txt).toOption.any (fun d => valFieldStr? d "outcome" == some baseOutcome &&
          valFieldStr? d "checker_sha256" == some baseSha && valFieldStr? d "case_sha256" == some sha &&
          valFieldStr? d "expect" == some baseExpect) then fs := fs.push (failure "base_log" [ca])
    let some casePath ← installedFixture root fixture | fs := fs.push (failure "case_missing" [ca]); continue
    let currentCase ← try treeSha256 casePath catch _ =>
      return { findings := fs.push (inputUnreadable ("checker/" ++ fixture) "installed case cannot be read"), timeouts := ts }
    if currentCase.toOption != some sha then fs := fs.push (failure "case_changed" [ca])
    let r ← run inp cid check target fixture
    if r.timeout then ts := ts.push { step := "repair_replay", msg := s!"repair {id}" }
    else if !meets expect r then fs := fs.push (failure "head_not_green" [ca] r.detail)
    for cleanPath in (#[registeredClean, clean]).toList.eraseDups.toArray do
      let cleanResult ← run inp cid check target cleanPath
      if cleanResult.timeout then ts := ts.push { step := "repair_replay", msg := s!"clean repair {id}" }
      else if !meets "green" cleanResult then fs := fs.push (failure "clean_broken" [ca] cleanResult.detail)
  let mut cardIds := #[]
  for card in cards do
    let parsed := do
      let id ← str "evidence/process/cards.toml" card "id"
      let state ← str "evidence/process/cards.toml" card "state"
      let claims ← strs "evidence/process/cards.toml" card "claimed_fixed"
      return (id, state, claims)
    let (id, state, claims) ← match parsed with | .error f => return { findings := fs.push f, timeouts := ts } | .ok v => pure v
    if cardIds.contains id then return { findings := fs.push (inputMalformed "evidence/process/cards.toml" "duplicate card"), timeouts := ts }
    cardIds := cardIds.push id
    if state == "done" then
      for cid in claims do
        if !fixed.contains cid then fs := fs.push (failure "no_test" [identityAnchor id, identityAnchor cid])
  return { findings := fs, timeouts := ts }
end V1.Controls.B108
/-! ## Adapter -/
namespace V1.Controls.B108
open V1 V1.Chain V1.Controls V1.Controls.B45

/-- Public APIs only; source and build stay outside the judged tree and installed fixtures. -/
def replayScript : String := r#"
import V1
open V1 V1.Chain V1.Controls

def main (args : List String) : IO UInt32 := do
  let [cid, check, target, fixture, work] := args | return 2
  let inp ← match ← CoreIn.load fixture { fixtureMode := true } with
    | .error _ => return 2 | .ok i => pure i
  let (_, edges) ← match expandGraph generatedEdgeSpecs inp.units {} false false with
    | .error _ => return 2 | .ok g => pure g
  let selected := edges.filter (fun e => e.check == check && e.toNode == target && e.status == .built)
  if selected.size != 1 then return 2
  let e := selected[0]!
  let result ← if let some c := allControls.find? (fun c => (cid.isEmpty || c.id == cid) && c.edges.any (·.check == check)) then
    if c.tierOf check == .file then
      match ← evalRegisteredAt c check target inp with
      | .error _ => pure (.fail #[{key := "replay_error", msg := "unavailable check"}])
      | .ok r => pure r
    else do
      let ctx ← match ← buildChainCtx fixture work none false with
        | .error _ => return 2 | .ok ctx => pure ctx
      let rs ← evaluateAllEdges ctx selected false
      pure (rs.getD e.key .missing)
  else do
    let ctx ← match ← buildChainCtx fixture work with
      | .error _ => return 2 | .ok ctx => pure ctx
    let rs ← evaluateAllEdges ctx selected false
    pure (rs.getD e.key .missing)
  match result with
  | .pass => IO.println "REPLAY-PASS"; return 0
  | .timeout _ _ => IO.println "REPLAY-TIMEOUT"; return 124
  | .missing => return 2
  | .fail fs =>
    for f in fs do IO.println ("REPLAY-KEY\t" ++ f.key)
    if fs.any (fun f => f.key.startsWith "timeout:") then return 124
    return 1
"#

def replay : ReplayAction := fun inp cid check target fixture => do
  if #["repair_red_green", "release_steps"].contains check then return { error := true }
  let some root ← checkerInstallRoot? | return { error := true }
  if ← inJudgedTree inp.tree root then return { error := true }
  let some src ← installedFixture root fixture | return { error := true }
  let work := root / ".control-work" / "B-108"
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
    if r.timedOut || r.exitCode == 124 then return { timeout := true }
    let keys := splitNonEmptyLines r.stdout |>.filterMap (fun l => if l.startsWith "REPLAY-KEY\t" then some (String.ofList (l.toList.drop 11)) else none)
    if r.exitCode == 0 && (splitNonEmptyLines r.stdout).contains "REPLAY-PASS" then return {}
    if r.exitCode == 1 && !keys.isEmpty then return { keys }
    return { error := true, detail := r.stdout ++ r.stderr }
  catch _ => return { error := true }
  finally removePathRec work

def core (inp : CoreIn) : IO CoreOut := do
  try coreWith replay inp
  catch _ => return CoreOut.ofFindings #[inputUnreadable "checker/install" "installed checker or fixture cannot be read"]

def control : Control := metadata "B-108" "repair_red_green" 1120 #["checker", "process"] "release:v1"
  #["case_missing", "case_changed", "base_not_red", "base_log", "no_code_change", "head_not_green", "clean_broken", "expect_changed", "no_test"]
  "case_missing:R2"
  #[("weakened", "case_changed:R1"), ("already-green", "base_not_red:R1"), ("no-test", "no_test:CardOther:X05"),
    ("missing", "input_missing:evidence/process/repairs.toml"), ("empty", "input_empty:evidence/process/repairs.toml"),
    ("malformed", "input_malformed:evidence/process/repairs.toml"), ("unreadable", "input_unreadable:evidence/process/repairs.toml"),
    ("reordered", "case_changed:R1")]
  #["--evidence:process/", "checker/chain/CONTROLS.toml", "checker/testdata/chain/", "checker/V1/"] core
  "Replay stages a fresh installed fixture outside the judged tree and uses public engine APIs in a bounded Lean subprocess; cleanup is unconditional."
end V1.Controls.B108
