import V1.Controls.B08

namespace V1.Controls.B40
open V1 V1.Chain V1.Controls V1.Controls.B08

/-! ## Core -/

inductive GlobToken where
  | literal (c : Char)
  | star
  | oneOf (cs : Array Char)
  deriving Inhabited

private def globTokens (s : String) : Option (Array GlobToken) := Id.run do
  let cs := s.toList.toArray
  let mut out := #[]
  let mut i := 0
  while i < cs.size do
    if cs[i]! == '*' then out := out.push .star
    else if cs[i]! == '[' then
      let mut j := i+1
      while j < cs.size && cs[j]! != ']' do j := j+1
      if j == cs.size || j == i+1 then return none
      let cls := cs.extract (i+1) j
      if cls.contains '-' || cls.contains '[' || cls.contains '!' || cls.contains '^' then return none
      out := out.push (.oneOf cls)
      i := j
    else if cs[i]! == ']' || cs[i]! == '?' then return none
    else out := out.push (.literal cs[i]!)
    i := i+1
  return some out

/-- Whole-string glob with the spec's '*' and explicit '[...]' classes. -/
def glob (pat text : String) : Bool := Id.run do
  let some ts := globTokens pat | return false
  let cs := text.toList.toArray
  let mut next := (Array.replicate (cs.size+1) false).set! cs.size true
  for i in [:ts.size] do
    let t := ts[ts.size-1-i]!
    let mut row := Array.replicate (cs.size+1) false
    for k in [:cs.size+1] do
      let j := cs.size-k
      let b := match t with
        | .literal c => j < cs.size && cs[j]! == c && next[j+1]!
        | .oneOf xs => j < cs.size && xs.contains cs[j]! && next[j+1]!
        | .star => next[j]! || (j < cs.size && row[j+1]!)
      row := row.set! j b
    next := row
  return next[0]!

structure Deferral where
  id : String
  ruling : String
  control : String
  expiry : String
  when : Instant
  owner : String
  /-- The approving ruling as the policy names it (`approved_by`, e.g. `R497 item 2`). -/
  approvedBy : String := ""
  /-- R506.3/.8/.9 (lane policyfiles, decision 2): whether this row blocks v1 is decided by R484.1's test in the Book I
      manifest (R539.5), not by its date. The policy says so with `judged_by = "R484.1 <criterion>"` (the test, then the
      manifest criterion that places the row's control, e.g. G25: the yard inventories, the scheduler, the launch state
      and the other controls come after the tag): approval data, its value the policy's. `some criterion` then. -/
  afterTag? : Option String := none

/-- The one test a deferral row may be judged by instead of its date (R484.1), and the rows that may claim it: R506's
    three (its items 3, 8 and 9 say so; R497's thirteen are dated deferrals). -/
def tagTest : String := "R484.1"
def tagTestApprovals : Array String := #["R506 item 3", "R506 item 8", "R506 item 9"]

/-- A Book I manifest criterion id (`G` and digits: G04, G25, ...). -/
def isCriterionId (s : String) : Bool :=
  match s.toList with
  | 'G' :: ds => !ds.isEmpty && ds.all Char.isDigit
  | _ => false

/-- A row's `judged_by` (absent: `none`, the date rule). Refused (`input_malformed:policy/DEFERRALS.toml`): a value that
    is not a string, names a test other than R484.1, claims R484.1 without naming the manifest criterion, or names one
    that is not a criterion id; and the claim on a row R506 did not approve. -/
def judgedBy (a : String) (r : Base.Value) (approved : String) : Except Finding (Option String) := do
  let some v := valField? r "judged_by" | return none
  let some s := valStr? v | throw (inputMalformed a "judged_by must be a string")
  let parts := (((trimStr s).splitOn " ").filter (!·.isEmpty)).toArray
  if parts[0]?.getD "" != tagTest then throw (inputMalformed a s!"judged_by names no known test: '{s}' (only {tagTest})")
  if parts.size < 2 then
    throw (inputMalformed a s!"judged_by claims {tagTest}'s test without naming the Book I manifest criterion")
  if parts.size != 2 || !isCriterionId parts[1]! then
    throw (inputMalformed a s!"judged_by must be '{tagTest} <criterion>' with a manifest criterion id (G25): '{s}'")
  if !tagTestApprovals.contains approved then
    throw (inputMalformed a s!"only R506's rows are judged by {tagTest}'s test; this row is approved by {approved}")
  return some parts[1]!

private def pinned (v : Base.Value) : Except Finding (Array Deferral) := do
  let a := "policy/DEFERRALS.toml"
  let rows ← tables a v "deferral"
  if rows.size != 16 then throw (inputMalformed a "exactly sixteen approved deferrals required")
  let mut out := #[]
  for r in rows do
    let id ← req a r "id"
    let ruling ← req a r "ruling"
    let control ← req a r "control"
    let expiry ← req a r "expiry"
    let when ← instant a expiry
    let owner ← req a r "owner"
    let approved ← req a r "approved_by"
    if !(#["R497 item 2", "R506 item 3", "R506 item 8", "R506 item 9"].contains approved) ||
        (globTokens control).isNone then throw (inputMalformed a "invalid approval or scope glob")
    let afterTag? ← judgedBy a r approved
    out := out.push { id, ruling, control, expiry, when, owner, approvedBy := approved, afterTag? }
  let ids := out.map (·.id)
  if !unique ids || !(List.range 16).all (fun i => ids.contains ("D" ++ pad2 (i+1))) then
    throw (inputMalformed a "deferral ids must be D01 through D16 exactly once")
  return out

structure OutcomeRow where
  id : String
  outcome : String
  when : Instant
  evidence : String
  newExpiry : String

private def outcomes (txt : String) : Except Finding (Array OutcomeRow) := do
  let a := "evidence/deferrals/OUTCOMES.tsv"
  let mut ls := txt.splitOn "\n"
  if ls.getLast? == some "" then ls := ls.dropLast
  if ls.head? != some "id\toutcome\tat\tevidence\tnew_expiry" then throw (inputMalformed a "wrong outcome header")
  let mut out := #[]
  -- Header-only is the explicitly specified empty set: no deferral has been completed or extended.
  for l in ls.drop 1 do
    let r := (l.splitOn "\t").toArray
    if r.size != 5 || r[0]!.isEmpty || !(#["done", "extended"].contains r[1]!) then
      throw (inputMalformed a "invalid outcome row")
    let when ← instant a r[2]!
    if r[3]!.isEmpty || (r[1]! == "done" && !r[4]!.isEmpty) then throw (inputMalformed a "invalid outcome evidence")
    out := out.push { id := r[0]!, outcome := r[1]!, when, evidence := r[3]!, newExpiry := r[4]! }
  if !unique (out.map (·.id)) then throw (inputMalformed a "duplicate outcome")
  return out

/-- An extension must be granted for this id and exact new-expiry bytes by the named eligible ruling. -/
def extensionGrant (id newExpiry : String) : String :=
  "deferral:" ++ id ++ ":" ++ String.ofList ((Base.Sha256.digest newExpiry.toUTF8).toList.take 16)

/-- The packet anchor of boot's captured control watch; a `done` outcome whose `evidence` is this anchor is judged on
    the capture. -/
def bootCaptureAnchor : String := "evidence/deferrals/BOOT-CONTROLS.tsv"

/-- One capture of boot's control watch (lane policyfiles, finding 3 and decision 2: the sixteen deferrals name boot
    controls, which no v1 controls report lists). `evidence/deferrals/BOOT-CONTROLS.tsv`, strict TSV like
    `policy/CONTROL-IDS.tsv`: the header `control  result  captured_at  register_sha256`, then one row per boot control
    the watch judged: its id (an id of `policy/CONTROL-IDS.tsv`, once), `GREEN` or `RED`, the capture's time (RFC 3339,
    the same in every row) and the SHA-256 of the register it ran on (the bytes of `policy/CONTROL-IDS.tsv`, the same in
    every row). -/
structure BootCapture where
  capturedAt : Instant
  results : Array (String × String)

/-- Parse a capture against the register this run reads (`registerSha`, `ids`) and `--at` (`now`). Every fault refuses
    the capture (`input_malformed:evidence/deferrals/BOOT-CONTROLS.tsv`, or the strict TSV's `input_empty`): another
    header or row shape, a repeated or unregistered control, a result other than `GREEN`/`RED`, two capture times or
    register digests, a register that is not this run's, or a capture taken after `--at`. -/
def bootCapture (txt registerSha : String) (ids : Array String) (now : Instant) : Except Finding BootCapture := do
  let a := bootCaptureAnchor
  let rows ← tsv a txt #["control", "result", "captured_at", "register_sha256"]
  if !unique (rows.map (·[0]!)) then throw (inputMalformed a "duplicate control in the capture")
  if rows.any (fun r => !ids.contains r[0]!) then throw (inputMalformed a "capture names a control not in policy/CONTROL-IDS.tsv")
  if rows.any (fun r => r[1]! != "GREEN" && r[1]! != "RED") then throw (inputMalformed a "capture result must be GREEN or RED")
  let atText := rows[0]![2]!
  let reg := rows[0]![3]!
  if rows.any (fun r => r[2]! != atText || r[3]! != reg) then
    throw (inputMalformed a "one capture: every row has the same captured_at and register_sha256")
  let capturedAt ← instant a atText
  if !isHexLower64 reg then throw (inputMalformed a "invalid register_sha256")
  if reg != registerSha then
    throw (inputMalformed a s!"the capture ran on register {reg}; policy/CONTROL-IDS.tsv is {registerSha}")
  if !capturedAt.le now then throw (inputMalformed a "capture taken after the evaluation (--at)")
  return { capturedAt, results := rows.map (fun r => (r[0]!, r[1]!)) }

/-- The time of a row's approval: the `at` of the ruling its `approved_by` names (`R497 item 2`: `R497`) in
    `policy/AUTHORITY.toml`, in force at `--at` and not retired then (as `AuthorityTable.grants`: by an in-force ruling
    dated at or before `--at`); `none` when the table does not hold it. -/
def approvalAt (authority : AuthorityTable) (now : Instant) (d : Deferral) : Option Instant :=
  let rid := (d.approvedBy.splitOn " ").headD ""
  let live := authority.rows.filter (fun r => r.status == "in-force" && r.atInstant.le now)
  let retired : Array String := live.foldl (fun acc r => acc ++ r.retires) #[]
  (live.find? (fun r => r.id == rid && !retired.contains r.id)).map (·.atInstant)

/-- A `done` outcome evidenced by boot's capture (decision 2): every boot control the row's scope glob matches in the
    register (`ids`; at least one) is `GREEN` in the capture (a matched control `RED` or absent from it is not done),
    and the capture was taken after the row's approval (`approvalAt`; it is at or before `--at` by `bootCapture`). -/
def capturedDone (cap? : Option BootCapture) (approved? : Option Instant) (ids : Array String) (d : Deferral) : Bool :=
  match cap?, approved? with
  | some cap, some approved =>
    let matched := ids.filter (glob d.control)
    !matched.isEmpty && !cap.capturedAt.le approved &&
      matched.all (fun m => cap.results.any (fun (c, r) => c == m && r == "GREEN"))
  | _, _ => false

/-- This run's controls report (`RunControl`: each control's PRESENT proof and the colour of its routes' edges in this
    run), or `none` when the run supplied none. Only the engine supplies it, as `inp.run?` (gofaster8 b40run): a
    release run (`V1.Chain.evaluateRelease`: `v1 chain --release`, `v1 tag`, `createTag`) makes it from its controls
    report and judges this edge after every other edge but `release_gate` (`V1.Chain.evaluateEdgesGateLast`,
    `runReportEdgeIds`). No file of the tree, the packet or the policy stands in for it, since a captured report proves
    nothing about this run. In a fixture run (and only there, like `.v1-inputs/flags.toml` for `--at`), when the engine
    supplied none, `<fixture>/.v1-inputs/run/CONTROLS.tsv` (`control  presence  verdict`) stands in for it. Either is
    refused: `input_empty` when it names no control, `input_malformed` when a control repeats or a presence or verdict
    is not one of its three values.
    Boot's captured control watch (`bootCapture`, `evidence/deferrals/BOOT-CONTROLS.tsv`) is not this run's report and
    never stands in for it: it evidences only a `done` outcome that names it, for the boot controls no v1 report lists. -/
def runFacts? (inp : CoreIn) : IO (Except Finding (Option (Array RunControl))) := do
  let a := "current-run/controls-report"
  let mut rows : Array RunControl := #[]
  if let some given := inp.run? then
    rows := given
  else
    if !inp.fixtureMode then return .ok none
    let treeRoot? ← try pure (some (← IO.FS.realPath inp.tree)) catch _ => pure none
    let some treeRoot := treeRoot? | return .error (inputUnreadable a "cannot resolve tree root")
    match ← checkedText treeRoot ".v1-inputs/run/CONTROLS.tsv" a with
    | .error f => return if f.key == (inputMissing a "").key then .ok none else .error f
    | .ok txt =>
      match tsv a txt #["control", "presence", "verdict"] with
      | .error f => return .error f
      | .ok cs => rows := cs.map fun c => ({ id := c[0]!, presence := c[1]!, verdict := c[2]! } : RunControl)
  -- A report naming no control shows nothing of this run (the fixture's strict TSV refuses it the same way).
  if rows.isEmpty then return .error (inputEmpty a "the controls report names no control")
  if !unique (rows.map (·.id)) then return .error (inputMalformed a "duplicate control in the controls report")
  if rows.any (fun c => !(#["PRESENT", "ABSENT", "UNRUN"].contains c.presence) ||
      !(#["GREEN", "RED", "UNRUN"].contains c.verdict)) then
    return .error (inputMalformed a "invalid presence or verdict in the controls report")
  return .ok (some rows)

/-- B-40's judgement: each approved row's outcome, in the policy's order, and the findings. The outcomes, none of them a
    finding by itself: `done` (completed on this run's report or on boot's capture), `extended` (an approved extension
    not yet passed), `after_tag` (an R484.1 row: decided by the manifest criterion, never expired by its date), `open`
    (not yet expired), `expired_unresolved` (its expiry passed without any of these: also a finding). -/
def judge (inp : CoreIn) : IO (Except Finding (Array (String × String) × Array Finding)) := do
  let result : ExceptT Finding IO (Array (String × String) × Array Finding) := do
    let now ← liftE (evaluation inp)
    let pt ← ExceptT.mk (policyText inp "DEFERRALS.toml")
    let p ← liftE (toml "policy/DEFERRALS.toml" pt >>= pinned)
    let authority ← ExceptT.mk inp.authority
    let idsTxt ← ExceptT.mk (policyText inp "CONTROL-IDS.tsv")
    let ids ← liftE (tsv "policy/CONTROL-IDS.tsv" idsTxt #["control"])
    if !unique (ids.map (·[0]!)) then throw (inputMalformed "policy/CONTROL-IDS.tsv" "duplicate registry control id")
    let lt ← ExceptT.mk (evidenceText inp "deferrals/DEFERRED.tsv")
    let la := "evidence/deferrals/DEFERRED.tsv"
    let live ← liftE (tsv la lt #["ruling", "control", "interim_check", "expiry", "owner", "disposition", "note"])
    if !unique (live.map (fun r => r[0]! ++ "\t" ++ r[1]!)) then throw (inputMalformed la "duplicate live deferral")
    for r in live do
      let _ ← liftE (instant la r[3]!)
      if (globTokens r[1]!).isNone then throw (inputMalformed la "invalid scope glob")
    let ot ← ExceptT.mk (evidenceText inp "deferrals/OUTCOMES.tsv")
    let os ← liftE (outcomes ot)
    for o in os do
      if !p.any (fun d => d.id == o.id) || !o.when.le now then throw (inputMalformed "evidence/deferrals/OUTCOMES.tsv" "unknown deferral or future outcome")
    -- Boot's captured control watch (decision 2), when the packet holds one: bound to this run's register and `--at`.
    let capRead ← (ExceptT.lift (evidenceText inp "deferrals/BOOT-CONTROLS.tsv") : ExceptT Finding IO (Except Finding String))
    let capture? : Option BootCapture ← match capRead with
      | .error f => if f.key == (inputMissing bootCaptureAnchor "").key then pure none else throw f
      | .ok ct => some <$> liftE (bootCapture ct (Base.Sha256.digest idsTxt.toUTF8) (ids.map (·[0]!)) now)
    -- This run's controls report (spec part 3), never a captured one: see `runFacts?`.
    let run? ← ExceptT.mk (runFacts? inp)
    let presentGreen := fun (id : String) =>
      run?.any (·.any (fun c => c.id == id && c.presence == "PRESENT" && c.verdict == "GREEN"))
    let mut fs := #[]
    let mut outs : Array (String × String) := #[]
    for d in p do
      let o? := os.find? (fun o => o.id == d.id)
      let mut expiry := d.when
      let mut extension := false
      let mut completed := false
      if let some o := o? then
        if o.outcome == "done" then
          -- Done only on evidence: this run's, the row's own controls PRESENT and their edges green (R379.2, R506.8):
          -- the one its evidence names and every control of `policy/CONTROL-IDS.tsv` its scope matches (at least one),
          -- as for the capture; or, for the boot controls no v1 report lists, boot's capture: every control the row's
          -- scope matches GREEN, captured after the row's approval and by `--at` (decision 2).
          let matched := (ids.map (·[0]!)).filter (glob d.control)
          let byRun := glob d.control o.evidence && presentGreen o.evidence &&
            !matched.isEmpty && matched.all presentGreen
          let byCapture := o.evidence == bootCaptureAnchor &&
            capturedDone capture? (approvalAt authority now d) (ids.map (·[0]!)) d
          if byRun || byCapture then completed := true
          else fs := fs.push (fail "done_unevidenced" d.id
            "done without its control PRESENT and green in this run, or every boot control of its scope GREEN in a capture taken after its approval")
        else
          let newAt ← liftE (instant "evidence/deferrals/OUTCOMES.tsv" o.newExpiry)
          let grant := extensionGrant d.id o.newExpiry
          if newAt.le d.when || !(authority.grants grant).contains o.evidence then
            fs := fs.push (fail "extension_unruled" d.id "extension lacks a later expiry and eligible owner grant")
          else
            expiry := newAt
            extension := true
      let exact? := live.find? (fun r => r[0]! == d.ruling && r[1]! == d.control)
      match exact? with
      | none =>
        let wider := live.any fun r => r[0]! == d.ruling && ids.any (fun x => glob r[1]! x[0]! && !glob d.control x[0]!) &&
          ids.any (fun x => glob r[1]! x[0]! && glob d.control x[0]!)
        fs := fs.push (fail (if wider then "widened" else "row_missing") d.id "approved live scope is missing or broadened")
      | some r =>
        if r[4]! != d.owner then fs := fs.push (fail "owner_changed" d.id "approved deferral owner changed")
        if r[3]! != d.expiry && !(extension && o?.any (fun o => o.newExpiry == r[3]!)) then
          fs := fs.push (fail "expiry_changed" d.id "live expiry changed without approved extension")
      -- R506.3/.8/.9: an R484.1 row is decided by its manifest criterion, not by its date (its own outcome, after_tag).
      let outcome :=
        if completed then "done"
        else if d.afterTag?.isSome then "after_tag"
        else if !now.le expiry then "expired_unresolved"
        else if extension then "extended"
        else "open"
      outs := outs.push (d.id, outcome)
      if outcome == "expired_unresolved" then fs := fs.push (fail "expired_unresolved" d.id "expiry passed without verified completion or a live extension")
      -- A deferred control (no done outcome) shown PRESENT in this run's report (spec part 4, last row).
      if !(o?.any (·.outcome == "done")) &&
          run?.any (·.any (fun c => glob d.control c.id && c.presence == "PRESENT")) then
        fs := fs.push (fail "shown_present" d.id "deferred control shown PRESENT in this run without a done outcome")
    for r in live do
      if !p.any (fun d => d.ruling == r[0]! && d.control == r[1]!) then
        fs := fs.push (fail "unapproved_row" (hashAnchor (r[0]! ++ "\t" ++ r[1]!)) "unapproved live deferral row")
    -- No report of this run, no certificate: a production run without one (not a release run, or one whose controls
    -- proof made no report) stays red here (`runFacts?`).
    if run?.isNone then
      fs := fs.push (inputMissing "current-run/controls-report" "no controls report of this run (supplied by the engine only)")
    return (outs, fs)
  result.run

def core (inp : CoreIn) : IO CoreOut := do
  match ← judge inp with
  | .ok (_, fs) => return CoreOut.ofFindings fs
  | .error f => return CoreOut.ofFindings #[f]

def control : Control := {
  id := "B-40", family := "release", scope := "global", control := "Dated deferrals retain approved scope, owner and expiry"
  redWhen := "altered, expired or unevidenced deferral", upstream := "deferral policy, outcomes, this run's controls report, boot's captured control watch, evaluation", release := "v1"
  note := "This run's controls report comes from the engine only: a release run (v1 chain --release, v1 tag) judges deferrals after every other edge but release_gate, with each control's PRESENT proof and the colour of its routes' edges in this run (CoreIn.run?; fixtures: .v1-inputs/run/CONTROLS.tsv). A production run without that report (not a release run, or one whose controls proof made none) is red on input_missing:current-run/controls-report. A done outcome whose evidence is evidence/deferrals/BOOT-CONTROLS.tsv (boot's captured control watch, bound to policy/CONTROL-IDS.tsv's digest, taken by --at) is complete when every boot control its scope matches is GREEN there and the capture follows its approving ruling's time in policy/AUTHORITY.toml. A row of R506's whose policy says judged_by = \"R484.1 <criterion>\" is judged after the tag (after_tag), never expired by its date; the claim without a criterion, or on another row, is input_malformed:policy/DEFERRALS.toml."
  -- RELGATE U8: C-16 and C-161 are merged into B-40's own registry row (merged_from), no registry rows of their own,
  -- so not folds: X10 refuses a claimed fold that is no registry row (fold_unbound).
  edges := #[{ id := "deferrals", fromPats := #["evidence", "policy", "evaluation"], toPat := "release:v1", check := "deferrals", status := .built, order := 1040 }]
  routes := #[
    { check := "deferrals", clean := "testdata/chain/B-40/clean", plant := "testdata/chain/B-40/plant-expired", target := "release:v1", key := "expired_unresolved:D01" },
    { check := "deferrals", clean := "testdata/chain/B-40/clean-capture", plant := "testdata/chain/B-40/plant-capture-red", target := "release:v1", key := "done_unevidenced:D08" }]
  plants := #[
    { check := "deferrals", fixture := "testdata/chain/B-40/plant-authority-schema", target := "release:v1", key := "input_malformed:policy/AUTHORITY.toml" },
    { check := "deferrals", fixture := "testdata/chain/B-40/plant-bydate", target := "release:v1", key := "done_unevidenced:D14" },
    { check := "deferrals", fixture := "testdata/chain/B-40/plant-capture-late", target := "release:v1", key := "input_malformed:evidence/deferrals/BOOT-CONTROLS.tsv" },
    { check := "deferrals", fixture := "testdata/chain/B-40/plant-digits", target := "release:v1", key := "unapproved_row:h218821883542" },
    { check := "deferrals", fixture := "testdata/chain/B-40/plant-empty", target := "release:v1", key := "input_empty:policy/DEFERRALS.toml" },
    { check := "deferrals", fixture := "testdata/chain/B-40/plant-extension", target := "release:v1", key := "extension_unruled:D01" },
    { check := "deferrals", fixture := "testdata/chain/B-40/plant-malformed", target := "release:v1", key := "input_malformed:policy/DEFERRALS.toml" },
    { check := "deferrals", fixture := "testdata/chain/B-40/plant-missing-at", target := "release:v1", key := "input_missing:--at" },
    { check := "deferrals", fixture := "testdata/chain/B-40/plant-missing-authority", target := "release:v1", key := "input_missing:policy/AUTHORITY.toml" },
    { check := "deferrals", fixture := "testdata/chain/B-40/plant-missing-claims", target := "release:v1", key := "input_missing:current-run/controls-report" },
    { check := "deferrals", fixture := "testdata/chain/B-40/plant-missing-evidence", target := "release:v1", key := "input_missing:--evidence" },
    { check := "deferrals", fixture := "testdata/chain/B-40/plant-missing-ids", target := "release:v1", key := "input_missing:policy/CONTROL-IDS.tsv" },
    { check := "deferrals", fixture := "testdata/chain/B-40/plant-missing-live", target := "release:v1", key := "input_missing:evidence/deferrals/DEFERRED.tsv" },
    { check := "deferrals", fixture := "testdata/chain/B-40/plant-missing-outcomes", target := "release:v1", key := "input_missing:evidence/deferrals/OUTCOMES.tsv" },
    { check := "deferrals", fixture := "testdata/chain/B-40/plant-missing-policy", target := "release:v1", key := "input_missing:policy/DEFERRALS.toml" },
    { check := "deferrals", fixture := "testdata/chain/B-40/plant-owner", target := "release:v1", key := "owner_changed:D04" },
    { check := "deferrals", fixture := "testdata/chain/B-40/plant-policy-root", target := "release:v1", key := "input_missing:--policy" },
    { check := "deferrals", fixture := "testdata/chain/B-40/plant-present", target := "release:v1", key := "shown_present:D14" },
    { check := "deferrals", fixture := "testdata/chain/B-40/plant-r484-nocriterion", target := "release:v1", key := "input_malformed:policy/DEFERRALS.toml" },
    { check := "deferrals", fixture := "testdata/chain/B-40/plant-reorder", target := "release:v1", key := "expired_unresolved:D01" },
    { check := "deferrals", fixture := "testdata/chain/B-40/plant-unreadable", target := "release:v1", key := "input_unreadable:policy/DEFERRALS.toml" },
    { check := "deferrals", fixture := "testdata/chain/B-40/plant-widened", target := "release:v1", key := "widened:D08" },
  ]
  inputs := #["--policy:DEFERRALS.toml", "--policy:CONTROL-IDS.tsv", "--policy:AUTHORITY.toml", "--evidence:deferrals", "--at", "this run's controls report (the engine; a fixture's .v1-inputs/run/CONTROLS.tsv)"]
  causes := #["row_missing", "widened", "owner_changed", "expiry_changed", "unapproved_row", "expired_unresolved", "extension_unruled", "done_unevidenced", "shown_present"]
  cores := #[("deferrals", .global core)]
}
end V1.Controls.B40

/-! ## Adapter -/
-- File-tier adapter is generated from control.cores.
