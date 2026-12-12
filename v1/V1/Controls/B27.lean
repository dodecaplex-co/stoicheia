import V1.Controls.B08

namespace V1.Controls.B27
open V1 V1.Chain V1.Controls V1.Controls.B08

/-! ## Core -/

private def jstr (a : String) (j : Lean.Json) (k : String) : Except Finding String :=
  (j.getObjValAs? String k).mapError (fun _ => inputMalformed a ("missing event string " ++ k))

private def jarr (a : String) (j : Lean.Json) : Except Finding (Array Lean.Json) :=
  j.getArr?.mapError (fun _ => inputMalformed a "expected event array")

structure Event where
  issue : Nat
  kind : String
  actor : String
  when : Instant
  body : String := ""
  label : String := ""

private def event (a : String) (issue : Nat) (j : Lean.Json) : Except Finding Event := do
  let kind ← jstr a j "event"
  let actor ← jstr a j "actor"
  let when ← jstr a j "created_at" >>= instant a
  if actor.isEmpty then throw (inputMalformed a "empty actor")
  let body ← if kind == "commented" then jstr a j "body" else pure ""
  let label ← if kind == "unlabeled" || kind == "labeled" then jstr a j "label" else pure ""
  if !(#["commented", "closed", "reopened", "unlabeled", "labeled"].contains kind) then
    throw (inputMalformed a "unsupported issue event")
  return { issue, kind, actor, when, body, label }

private def publicObservation (a txt expected : String) (now : Instant) : Except Finding Observation := do
  let o ← observation a txt
  let captured ← instant a o.observed_at
  if o.repo != "public" || o.status != 200 || !o.request.startsWith "GET " ||
      !containsSub o.request "issues" || !containsSub o.request expected || !captured.le now then
    throw (inputMalformed a "wrong repository, request, status or future observation")
  return o

private def checkTime (issue : Nat) (ev : Event) (cutoff endAt : Instant)
    (done? read? : Option Instant) : Array Finding := Id.run do
  let a := s!"issue/{issue}"
  let mut fs := #[]
  if !cutoff.le ev.when then fs := fs.push (fail "before_cutover" a "batch-D act precedes cutover")
  if !ev.when.le endAt then fs := fs.push (fail "after_tag" a "batch-D act is after tag/evaluation")
  if !done?.any (fun d => d.le ev.when) then fs := fs.push (fail "before_step_done" a "batch-D act precedes completed step")
  if !read?.any (fun r => r.le ev.when) then fs := fs.push (fail "before_evidence_read" a "batch-D act precedes captain's evidence read")
  return fs

def core (inp : CoreIn) : IO CoreOut := do
  let result : ExceptT Finding IO CoreOut := do
    let now ← liftE (evaluation inp)
    let acts ← ExceptT.mk (evidenceText inp "issues/ACTS.tsv")
    let aa := "evidence/issues/ACTS.tsv"
    let rows ← liftE (tsv aa acts #["issue", "step", "action", "comment_sha256"])
    if rows.size != 14 || !unique (rows.map (·[0]!)) || rows.any (fun r =>
        r[0]!.toNat?.isNone || r[0]!.toNat! == 0 || toString r[0]!.toNat! != r[0]! || !(#["close", "unlabel"].contains r[2]!) || !isHexLower64 r[3]!) then
      return CoreOut.ofFindings #[fail "size" "roster" "roster needs fourteen distinct positive issue numbers and valid actions/digests"]
    let pt ← ExceptT.mk (policyText inp "BATCH-D.toml")
    let pa := "policy/BATCH-D.toml"
    let policy ← liftE (toml pa pt)
    let pin ← liftE (digestField pa policy "roster_sha256")
    let ruling ← liftE (req pa policy "ruling")
    let actor ← liftE (req pa policy "actor")
    let label ← liftE (req pa policy "label")
    if !(#["R439", "R603"].contains ruling) || pin != Base.Sha256.digest acts.toUTF8 then
      throw (inputMalformed pa "roster is not the owner-pinned ACTS.tsv")
    let doneTxt ← ExceptT.mk (evidenceText inp "steps/DONE.tsv")
    let da := "evidence/steps/DONE.tsv"
    let doneRows ← liftE (tsv da doneTxt #["step", "done_at", "test", "result_sha256"])
    let readTxt ← ExceptT.mk (evidenceText inp "steps/READ.tsv")
    let ra := "evidence/steps/READ.tsv"
    let readRows ← liftE (tsv ra readTxt #["step", "read_at", "evidence_sha256", "reader"])
    if !unique (doneRows.map (·[0]!)) then throw (inputMalformed da "duplicate step receipt")
    if !unique (readRows.map (·[0]!)) then throw (inputMalformed ra "duplicate step receipt")
    for r in doneRows do
      let _ ← liftE (instant da r[1]!)
      if !isHexLower64 r[3]! then throw (inputMalformed da "bad step result digest")
    for r in readRows do
      let _ ← liftE (instant ra r[1]!)
      if !isHexLower64 r[2]! then throw (inputMalformed ra "bad evidence read digest")
    let cutTxt ← ExceptT.mk (evidenceText inp "cutover/CUTOVER.toml")
    let ca := "evidence/cutover/CUTOVER.toml"
    let cut ← liftE (toml ca cutTxt)
    let cutAt ← liftE (req ca cut "at" >>= instant ca)
    let mut endAt := now
    -- Explicitly optional before tagging: only its absence (`input_missing:evidence/release/TAG.toml`, no `release/`
    -- or no file in it) selects the absence branch. A present malformed or empty TAG file, a link, a FIFO or a
    -- non-folder `release`, or one that cannot be read, fails closed on the reader's own key.
    let tagRead ← (ExceptT.lift (evidenceText inp "release/TAG.toml") : ExceptT Finding IO (Except Finding String))
    let tagTxt? ← match tagRead with
      | .error f => if f.key == (inputMissing "evidence/release/TAG.toml" "").key then pure none else throw f
      | .ok txt => pure (some txt)
    if let some txt := tagTxt? then
      let v ← liftE (toml "evidence/release/TAG.toml" txt)
      endAt ← liftE (req "evidence/release/TAG.toml" v "at" >>= instant "evidence/release/TAG.toml")
      if !endAt.le now then throw (inputMalformed "evidence/release/TAG.toml" "tag is after evaluation")
    if !cutAt.le endAt then throw (inputMalformed ca "cutover is after tag/evaluation")
    let timelineTxt ← ExceptT.mk (evidenceText inp "issues/TIMELINES.pretag.json")
    let ta := "evidence/issues/TIMELINES.pretag.json"
    let timelines ← liftE (publicObservation ta timelineTxt "timelines" now)
    let timelineObj ← liftE (timelines.body.getObj?.mapError (fun _ => inputMalformed ta "timelines body must map issue numbers to arrays"))
    let timelineAt ← liftE (instant ta timelines.observed_at)
    let oursTxt ← ExceptT.mk (evidenceText inp "issues/OUR-EVENTS.pretag.json")
    let oa := "evidence/issues/OUR-EVENTS.pretag.json"
    let ours ← liftE (publicObservation oa oursTxt "events" now)
    let ourAt ← liftE (instant oa ours.observed_at)
    let ourRows ← liftE (jarr oa ours.body)
    let mut ourEvents := #[]
    for j in ourRows do
      let n ← liftE ((j.getObjValAs? Nat "issue").mapError (fun _ => inputMalformed oa "event has no issue number"))
      if n == 0 then throw (inputMalformed oa "issue number must be positive")
      let ev ← liftE (event oa n j)
      if ev.actor != actor then throw (inputMalformed oa "OUR-EVENTS includes another actor")
      if !ev.when.le ourAt then throw (inputMalformed oa "event is after its observation")
      ourEvents := ourEvents.push ev
    let mut fs := #[]
    for (issue, js) in timelineObj.toArray do
      let some n := issue.toNat? | throw (inputMalformed ta "invalid timeline issue number")
      if n == 0 || toString n != issue then throw (inputMalformed ta "noncanonical timeline issue number")
      for j in (← liftE (jarr ta js)) do
        let ev ← liftE (event ta n j)
        if !ev.when.le timelineAt then throw (inputMalformed ta "event is after its observation")
        if ev.actor == actor && (#["commented", "closed", "unlabeled"].contains ev.kind) &&
            !rows.any (fun r => r[0]!.toNat! == n) then
          fs := fs.push (fail "not_in_roster" s!"issue/{n}" "line actor timeline act is outside batch D")
    for ev in ourEvents do
      if (#["commented", "closed", "unlabeled"].contains ev.kind) && !rows.any (fun r => r[0]!.toNat! == ev.issue) then
        fs := fs.push (fail "not_in_roster" s!"issue/{ev.issue}" "line actor acted on an issue outside batch D")
      else if rows.any (fun r => r[0]!.toNat! == ev.issue) then
        let js ← liftE ((timelines.body.getObjVal? (toString ev.issue)).mapError (fun _ => inputMalformed ta "roster event absent from timeline capture"))
        let mut found := false
        for j in (← liftE (jarr ta js)) do
          let t ← liftE (event ta ev.issue j)
          if t.actor == ev.actor && t.kind == ev.kind && t.when.le ev.when && ev.when.le t.when && t.body == ev.body && t.label == ev.label then found := true
        if !found then throw (inputMalformed oa "actor event contradicts the timeline capture")
    for r in rows do
      let n := r[0]!.toNat!
      let a := s!"issue/{n}"
      let doneRow := doneRows.find? (fun d => d[0]! == r[1]!)
      let readRow := readRows.find? (fun d => d[0]! == r[1]!)
      let done? := doneRow.bind (fun d => parseRfc3339 d[1]!)
      let read? := readRow.bind fun rr => do
        let d ← doneRow
        if rr[3]! != "captain" || rr[2]! != d[3]! then none
        else
          let dt ← parseRfc3339 d[1]!
          let rt ← parseRfc3339 rr[1]!
          if dt.le rt then some rt else none
      let j := (timelines.body.getObjVal? r[0]!).toOption
      let mut events : Array Event := #[]
      if let some j := j then
        for j in (← liftE (jarr ta j)) do events := events.push (← liftE (event ta n j))
      -- Reverse events cannot be hidden by a previously closed/unlabeled event.
      let matching := (events.filter (fun e => e.actor == actor)).qsort (fun a b => a.when.le b.when && !b.when.le a.when)
      let comments := matching.filter (fun e => e.kind == "commented")
      if comments.isEmpty then fs := fs.push (fail "comment_missing" a "approved batch-D comment absent")
      for ev in comments do
        if Base.Sha256.digest ev.body.toUTF8 != r[3]! then fs := fs.push (fail "comment_differs" a "batch-D comment bytes differ")
        fs := fs ++ checkTime n ev cutAt endAt done? read?
      let actions := (events.qsort (fun a b => a.when.le b.when && !b.when.le a.when)).filter (fun ev => if r[2]! == "close" then ev.kind == "closed" || ev.kind == "reopened"
        else (ev.kind == "unlabeled" || ev.kind == "labeled") && ev.label == label)
      let last? := actions.back?
      let actionKind := if r[2]! == "close" then "closed" else "unlabeled"
      let ambiguous := actions.any fun a => actions.any fun b => a.kind != b.kind && a.when.le b.when && b.when.le a.when
      if ambiguous || !last?.any (fun ev => ev.kind == actionKind && ev.actor == actor) || done?.isNone || read?.isNone then
        fs := fs.push (fail "action_missing" a "batch-D action owed; pending until step and captain read are complete")
      for ev in actions do
        if ev.kind == actionKind && ev.actor == actor then fs := fs ++ checkTime n ev cutAt endAt done? read?
      -- An act of the line actor on a roster issue that its row does not approve (a close of an `unlabel` row, an
      -- unlabel of a `close` row, or of another label) is outside batch D, as an act on an issue off the roster.
      for ev in matching do
        if (ev.kind == "closed" && r[2]! != "close") ||
            (ev.kind == "unlabeled" && (r[2]! != "unlabel" || ev.label != label)) then
          fs := fs.push (fail "not_in_roster" a "line actor act on a roster issue is not its approved action")
      -- Every claimed captain act must also occur in the complete actor event capture.
      for ev in comments ++ actions.filter (fun ev => ev.kind == actionKind && ev.actor == actor) do
        if !ourEvents.any (fun o => o.issue == n && o.kind == ev.kind && o.when.le ev.when && ev.when.le o.when && o.body == ev.body && o.label == ev.label) then
          throw (inputMalformed oa "timeline act missing from OUR-EVENTS capture")
    return CoreOut.ofFindings fs
  match ← result.run with
  | .ok out => return out
  | .error f => return CoreOut.ofFindings #[f]

def control : Control := {
  id := "B-27", family := "release", scope := "global", control := "All fourteen batch-D issue acts follow their step and evidence read"
  redWhen := "missing, early, late, altered or off-roster act", upstream := "roster policy, observations, receipts, cutover, tag, evaluation", release := "v1"
  -- RELGATE U8: C-121 is merged into B-27's own registry row (merged_from), no registry row of its own,
  -- so not a fold: X10 refuses a claimed fold that is no registry row (fold_unbound).
  edges := #[{ id := "batch_d_acts", fromPats := #["evidence", "cutover", "release-inputs", "policy", "evaluation"], toPat := "release:v1", check := "batch_d_acts", status := .built, order := 1030 }]
  routes := #[{ check := "batch_d_acts", clean := "testdata/chain/B-27/clean", plant := "testdata/chain/B-27/plant-early", target := "release:v1", key := "before_evidence_read:issue/103" }]
  plants := #[
    { check := "batch_d_acts", fixture := "testdata/chain/B-27/plant-binding", target := "release:v1", key := "before_evidence_read:issue/101" },
    { check := "batch_d_acts", fixture := "testdata/chain/B-27/plant-empty", target := "release:v1", key := "input_empty:evidence/issues/ACTS.tsv" },
    { check := "batch_d_acts", fixture := "testdata/chain/B-27/plant-envelope", target := "release:v1", key := "input_malformed:evidence/issues/TIMELINES.pretag.json" },
    { check := "batch_d_acts", fixture := "testdata/chain/B-27/plant-malformed", target := "release:v1", key := "input_malformed:evidence/issues/ACTS.tsv" },
    { check := "batch_d_acts", fixture := "testdata/chain/B-27/plant-missing", target := "release:v1", key := "action_missing:issue/110" },
    { check := "batch_d_acts", fixture := "testdata/chain/B-27/plant-missing-at", target := "release:v1", key := "input_missing:--at" },
    { check := "batch_d_acts", fixture := "testdata/chain/B-27/plant-missing-cutover", target := "release:v1", key := "input_missing:evidence/cutover/CUTOVER.toml" },
    { check := "batch_d_acts", fixture := "testdata/chain/B-27/plant-missing-done", target := "release:v1", key := "input_missing:evidence/steps/DONE.tsv" },
    { check := "batch_d_acts", fixture := "testdata/chain/B-27/plant-missing-events", target := "release:v1", key := "input_missing:evidence/issues/OUR-EVENTS.pretag.json" },
    { check := "batch_d_acts", fixture := "testdata/chain/B-27/plant-missing-evidence", target := "release:v1", key := "input_missing:--evidence" },
    { check := "batch_d_acts", fixture := "testdata/chain/B-27/plant-missing-pin", target := "release:v1", key := "input_missing:policy/BATCH-D.toml" },
    { check := "batch_d_acts", fixture := "testdata/chain/B-27/plant-missing-read", target := "release:v1", key := "input_missing:evidence/steps/READ.tsv" },
    { check := "batch_d_acts", fixture := "testdata/chain/B-27/plant-missing-roster", target := "release:v1", key := "input_missing:evidence/issues/ACTS.tsv" },
    { check := "batch_d_acts", fixture := "testdata/chain/B-27/plant-missing-timelines", target := "release:v1", key := "input_missing:evidence/issues/TIMELINES.pretag.json" },
    { check := "batch_d_acts", fixture := "testdata/chain/B-27/plant-offroster", target := "release:v1", key := "not_in_roster:issue/120" },
    { check := "batch_d_acts", fixture := "testdata/chain/B-27/plant-policy-root", target := "release:v1", key := "input_missing:--policy" },
    { check := "batch_d_acts", fixture := "testdata/chain/B-27/plant-precutover", target := "release:v1", key := "before_cutover:issue/101" },
    { check := "batch_d_acts", fixture := "testdata/chain/B-27/plant-reorder", target := "release:v1", key := "before_evidence_read:issue/103" },
    { check := "batch_d_acts", fixture := "testdata/chain/B-27/plant-roster", target := "release:v1", key := "size:roster" },
    { check := "batch_d_acts", fixture := "testdata/chain/B-27/plant-unreadable", target := "release:v1", key := "input_unreadable:evidence/issues/ACTS.tsv" },
  ]
  inputs := #["--evidence:issues", "--evidence:steps", "--evidence:cutover/CUTOVER.toml", "--evidence:release/TAG.toml (optional before tag)", "--policy:BATCH-D.toml", "--at"]
  causes := #["size", "comment_missing", "action_missing", "comment_differs", "before_cutover", "before_step_done", "before_evidence_read", "after_tag", "not_in_roster"]
  cores := #[("batch_d_acts", .global core)]
}
end V1.Controls.B27

/-! ## Adapter -/
-- File-tier adapter is generated from control.cores.
