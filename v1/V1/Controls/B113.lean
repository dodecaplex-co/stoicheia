import V1.Controls.B108
import V1.Controls.X10
namespace V1.Controls.B113
open V1 V1.Chain V1.Controls V1.Controls.B45 V1.Controls.B108
/-! ## Core -/

/-- The register rules, with G25's fact (`controlsInTag`) computed by the installed checker
    (`tagRefusesUnprovedControls`), never a packet assertion, and only once the inputs have loaded. G25 holds only when
    that fact is true and the installed map routes `release:v1` through the built `release_gate` edge.
    The card rule (R718.1, applying R440's rule for the tag): a row that does not protect the release and is guarded
    by a card counts when that card is on the board `In work` (`card_not_in_work` otherwise) and its `delivery.test`
    names its test, a string not blank once trimmed (`test_unnamed` otherwise; the test need not have run, and the
    delivery's `result` and `evidence` are not read); a protecting row is `code_required` whatever its card says, so
    it counts only through a v1 check that resolves (`code_unresolved` otherwise). -/
def coreWithM (controlsInTag : IO Bool) (inp : CoreIn) : IO CoreOut := do
  let whys ← match ← loadRows inp "process/FIVE-WHYS.jsonl" with | .error f => return CoreOut.ofFindings #[f] | .ok v => pure v
  let cards ← match ← loadRows inp "process/CARDS.jsonl" with | .error f => return CoreOut.ofFindings #[f] | .ok v => pure v
  let policy ← match (← readPacket inp true "RELEASE-PROTECTING.toml") >>= toml "policy/RELEASE-PROTECTING.toml" with
    | .error f => return CoreOut.ofFindings #[f] | .ok v => pure v
  let lists := do
    let p ← strs "policy/RELEASE-PROTECTING.toml" policy "protecting"
    let n ← strs "policy/RELEASE-PROTECTING.toml" policy "not_protecting"
    if p.toList.eraseDups.length != p.size || n.toList.eraseDups.length != n.size then
      throw (inputMalformed "policy/RELEASE-PROTECTING.toml" "duplicate classification")
    return (p, n)
  let (protecting, other) ← match lists with | .error f => return CoreOut.ofFindings #[f] | .ok v => pure v
  let some root ← checkerInstallRoot? | return CoreOut.ofFindings #[inputMissing "checker/install" "missing installed checker"]
  -- Read through `readInstalled` first (as B-45's `checkWith`), so an empty map is `input_empty` and one that cannot be
  -- read (not UTF-8, no read permission) `input_unreadable`; only a map that reads and does not parse is
  -- `input_malformed`. (A linked or special map is no installation: `checkerInstallRoot?` asks a regular file.)
  match ← readInstalled "chain/LINKS.toml" with
  | .error f => return CoreOut.ofFindings #[f]
  | .ok _ => pure ()
  let specs ← match ← parseLinksToml (root / "chain/LINKS.toml") with
    | .error _ => return CoreOut.ofFindings #[inputMalformed "checker/chain/LINKS.toml" "map unavailable"] | .ok v => pure v
  let tests ← match ← readInstalled "Tests.lean" with | .error f => return CoreOut.ofFindings #[f] | .ok v => pure v
  let waveTests ← match ← readInstalled "TestsW08.lean" with
    | .error f => return CoreOut.ofFindings #[f] | .ok v => pure v
  let testSource := tests ++ waveTests
  let resolves := fun name => specs.any (fun e => e.check == name && e.status == .built) || containsSub testSource ("check \"" ++ name ++ "\"")
  let mut fs := #[]
  let gateRoute := specs.any (fun e => e.id == "release_gate" && e.check == "release_gate" &&
    e.toPat == "release:v1" && e.status == .built)
  if !(← controlsInTag) || !gateRoute then fs := fs.push (failure "g25_not_in_tag")
  let mut seenCards := #[]
  for card in cards do
    let parsed := do
      let id ← str "evidence/process/CARDS.jsonl" card "id"
      let _ ← str "evidence/process/CARDS.jsonl" card "state"
      let delivery ← field "evidence/process/CARDS.jsonl" card "delivery"
      if (valDict? delivery).isNone then throw (inputMalformed "evidence/process/CARDS.jsonl" "delivery must be an object")
      return id
    let id ← match parsed with | .error f => return CoreOut.ofFindings #[f] | .ok v => pure v
    if seenCards.contains id then return CoreOut.ofFindings #[inputMalformed "evidence/process/CARDS.jsonl" "duplicate card"]
    seenCards := seenCards.push id
  let mut ids := #[]
  for row in whys do
    let a := "evidence/process/FIVE-WHYS.jsonl"
    let parsed := do
      let id ← str a row "id"
      let _ ← str a row "ask"
      let guard ← field a row "guard"
      let kind ← str a guard "kind"
      if kind != "code" && kind != "card" then throw (inputMalformed a "invalid guard kind")
      let ref ← str a guard (if kind == "code" then "check" else "card")
      return (id, kind, ref)
    let (id, kind, ref) ← match parsed with | .error f => return CoreOut.ofFindings #[f] | .ok v => pure v
    if ids.contains id then return CoreOut.ofFindings #[inputMalformed a "duplicate five-whys id"]
    ids := ids.push id
    -- An id holding `:` (the key's separator) or equal to this control's id is hashed too: the key keeps its grammar.
    let ca := if id.contains ':' || id == "B-113" then hashAnchor id else identityAnchor id
    if protecting.contains id == other.contains id then fs := fs.push (failure "unclassified" [ca])
    if kind == "code" then
      if !resolves ref then fs := fs.push (failure "code_unresolved" [ca])
    else
      if protecting.contains id then
        fs := fs.push (failure "code_required" [ca])
        continue
      let some card := cards.find? (fun c => valFieldStr? c "id" == some ref)
        | fs := fs.push (failure "card_not_in_work" [ca]); continue
      if valFieldStr? card "state" != some "In work" then fs := fs.push (failure "card_not_in_work" [ca])
      let test := (valField? card "delivery").bind (fun d => valFieldStr? d "test")
      if !test.any (fun t => !(trimStr t).isEmpty) then fs := fs.push (failure "test_unnamed" [ca])
  if (protecting ++ other).any (fun id => !ids.contains id) then
    fs := fs.push (inputMalformed "policy/RELEASE-PROTECTING.toml" "classification names unknown register row")
  return CoreOut.ofFindings fs

/-- The register rules with G25's fact given (tests). -/
def coreWith (controlsInTag : Bool) (inp : CoreIn) : IO CoreOut := coreWithM (pure controlsInTag) inp

/-- The release decision's core as the engine registers it for every `release_gate` edge
    (`X10.releaseGateCoreWith`); a test hands in a faulty one. -/
abbrev ReleaseGate := CoreIn → X10.ReleaseFacts → IO CoreOut

/-- G25 (R350.6; B-113 spec part 1: the tag's gates include the controls gate), executed and never read from source.
    Every tag path decides through the release gate: `v1 tag` and `V1.Tag.createTag` call `tagRelease`
    (`V1/TagRelease.lean`), which judges each `release_gate` edge last with `X10.releaseGateCoreWith`
    (`V1.Chain.evaluateEdgesGateLast`). This runs `gate` on this input in production mode, without the outside packets
    and with a tree that is no folder (`/dev/null`; the controls part of the decision reads none of them, and the
    judged tree is not B-113's input: the gate's tree digest walks nothing and no unreadable file of the judged tree
    can throw), twice: with no controls report, and with a report that names one
    v1 control `ABSENT`. The fact holds when the first is refused on `report_absent:controls` and the second on an
    `absent:B-113` key. It shows that the tag refuses unproved controls, not that a run supplies a controls report: the
    release runs do (`v1 chain --release`, `v1 tag`, `createTag` prove the running checker's controls first and hand
    that report to the gate: `V1.Chain.evaluateRelease`), and X10 refuses any other production run on
    `report_absent:controls`. A gate that throws has not shown the refusal: the fact is false.
    B-113 cannot import TagRelease: TagRelease → Registry → All → B113 would be a cycle. -/
def tagRefusesUnprovedControls (gate : ReleaseGate) (inp : CoreIn) : IO Bool := do
  let probe := { inp with tree := "/dev/null", fixtureMode := false, release := "v1", evidence? := none, policy? := none }
  let facts : X10.ReleaseFacts := { v1Digest? := some "", linksDigest? := some "" }
  let absentEntry : X10.ControlRecordInfo := { id := "B-113", status := "ABSENT", reason := "B-113 G25 probe" }
  let report : X10.ControlsReport :=
    { v1Sha256 := ""
      linksSha256 := ""
      registrySha256 := ""
      provedAt := ""
      entries := #[absentEntry]
      callCoverageComplete := false
      calledChecks := #[] }
  try
    let bare ← gate probe facts
    let named ← gate probe { facts with controlsReport? := some report }
    return bare.findings.any (·.key == "report_absent:controls") && named.findings.any (·.key == "absent:B-113")
  catch _ => return false

/-- The register rules with G25 computed from `gate`. -/
def coreGate (gate : ReleaseGate) (inp : CoreIn) : IO CoreOut :=
  coreWithM (tagRefusesUnprovedControls gate inp) inp

def core (inp : CoreIn) : IO CoreOut := coreGate X10.releaseGateCoreWith inp

def readyControl : Control := metadata "B-113" "fivewhys_release_guards" 1130 #["checker", "process", "policy"] "process-ok"
  #["unclassified", "code_required", "code_unresolved", "card_not_in_work", "test_unnamed", "g25_not_in_tag"]
  "code_required:FW-1"
  #[("state", "card_not_in_work:FW-2"), ("delivery", "test_unnamed:FW-2"),
    ("missing", "input_missing:evidence/process/FIVE-WHYS.jsonl"), ("empty", "input_empty:evidence/process/FIVE-WHYS.jsonl"),
    ("malformed", "input_malformed:evidence/process/FIVE-WHYS.jsonl"), ("unreadable", "input_unreadable:evidence/process/FIVE-WHYS.jsonl"),
    ("reordered", "code_required:FW-1")]
  #["--evidence:process/", "--policy:RELEASE-PROTECTING.toml", "checker/chain/LINKS.toml", "checker/Tests.lean", "checker/TestsW08.lean", "checker/V1/Controls/X10.lean"] core
  "Edge id fivewhys_release_guards avoids P04's fivewhys_guards; behavior is B-113. G25 is executed, not read from source: the release gate core every tag path reaches (X10, through tagRelease) must refuse a missing controls report and a report naming a v1 control ABSENT, and the installed map must route release:v1 through the built release_gate edge."

/-- Built since the gate fact exists (I1 step `b113-tag-controls-gate`; R662.3): the route and plants that
    `readyControl` held while the frozen Tag had no controls gate are the control's own. -/
def control : Control := readyControl
end V1.Controls.B113
/-! ## Adapter -/
-- Tier file; no manual binding.
