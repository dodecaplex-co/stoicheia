import V1.Controls.P01
import V1.Controls.P04
namespace V1.Controls.P02
open V1 V1.Chain V1.Controls Process Lean
private def finding := Process.findingFor "P02"

private def rulingLess (a b : String) : Bool :=
  if a.toList.head? != b.toList.head? then a < b
  else (String.ofList (a.toList.drop 1)).toNat?.getD 0 < (String.ofList (b.toList.drop 1)).toNat?.getD 0

structure Ruling where
  id : String
  whenText : String
  atTime : Instant
  deriving Inhabited
structure State where
  rulings : Array Ruling
  /-- Every distinct ruling id, timed or not: the script's `len(rs)`. -/
  total : Nat
  landed : Array String
  staged : Table
  main : String
  now : Instant
  limit : Nat
  deriving Inhabited

-- The old PST-only date spelling is input syntax, not an owner-ruled threshold.
def rulingTime (r : Json) : Option (String × Instant) := do
  let current := js r "when"
  let text ← if !current.isEmpty then
      pure (P04.normalizedAt (current.replace " " "T"))
    else do
      let (_, m) ← Base.Regex.search
        (Base.Regex.const "(\\d{4}-\\d{2}-\\d{2})(?:[ T](\\d{1,2}:\\d{2}(?::\\d{2})?))?")
        (Base.str (js r "when_PST"))
      let date ← (m.caps[0]?).bind (fun x => x)
      let clock := ((m.caps[1]?).bind (fun x => x)).map Base.text |>.getD "00:00"
      let parts := clock.splitOn ":"
      let hour ← (parts.headD "").toNat?
      let minute ← (parts[1]?.getD "").toNat?
      let second ← (parts[2]?.getD "00").toNat?
      pure (Base.text date ++ s!"T{pad hour 2}:{pad minute 2}:{pad second 2}-08:00")
  return (text, ← parseRfc3339 text)

def load (inp : CoreIn) : CheckM State := do
  let cap ← capture inp "p02" #["rulings.jsonl", "main.sha", "main-events.jsonl", "STAGED.tsv"]
  let now ← evaluation inp "p02" cap
  let rs ← rows inp "p02" "rulings.jsonl"
  let mut rulings := #[]
  let mut seen : Array String := #[]
  let mut untimed : Array String := #[]
  for r in rs do
    let id ← nonempty "evidence/process/p02/rulings.jsonl" r "id"
    -- One record per ruling: a second record could shadow (or be shadowed by) a late or malformed one, so the
    -- packet is refused rather than one of them chosen (S5 wave 2, P02 F2).
    require (!seen.contains id) "evidence/process/p02/rulings.jsonl" "duplicate ruling identity"
    seen := seen.push id
    -- The script keeps a ruling it cannot date (`t = None`, e.g. a legacy `when_PST` of "13 Nov"): counted, never
    -- late. Only one that is also missing from main is refused below (review W11, hole 2).
    match rulingTime r with
    | some (whenText, atTime) => rulings := rulings.push ⟨id, whenText, atTime⟩
    | none => untimed := untimed.push id
  let main := trim (← packet inp "p02" "main.sha")
  require (hex main 40) "evidence/process/p02/main.sha" "expected 40 hex"
  let events ← rows inp "p02" "main-events.jsonl"
  let mut landed := #[]
  for ev in events do
    let kind ← nonempty "evidence/process/p02/main-events.jsonl" ev "kind"
    if kind == "ruling" then
      let id ← nonempty "evidence/process/p02/main-events.jsonl" (jv ev "detail") "id"
      landed := landed.push id
  -- An undated ruling not on main cannot be shown within the limit: fail closed, as before.
  for id in untimed do
    require (landed.contains id) "evidence/process/p02/rulings.jsonl" "missing/invalid ruling time"
  let staged ← tsv inp "p02" "STAGED.tsv" #["branch", "ruling"] true
  -- A staged row names a branch and a ruling; an empty cell is malformed, never silently unmatched (S5 wave 2, P02 F3).
  for row in staged.rows do
    require (!(trim (cell staged row "branch")).isEmpty && !(trim (cell staged row "ruling")).isEmpty)
      "evidence/process/p02/STAGED.tsv" "empty staged field"
  let pol ← policy inp "p02" #["record_limit_min"]
  return { rulings, total := seen.size, landed, staged, main, now, limit := ← policyNat pol "record_limit_min" }

def missing (s : State) : Array Ruling := s.rulings.filter (fun r => !s.landed.contains r.id)
def overdue (s : State) : Array Ruling := (missing s).filter (fun r => late s.now r.atTime s.limit)

/-- One finding per late ruling, oldest first (ties by id): its message gives the limit and, for a staged ruling, the
    branches it is staged on (P02 part 4: staged is not landed, and the message says where it is staged; S5 wave 2,
    P02 F1). -/
def core (inp : CoreIn) : IO CoreOut := outcome do
  let s ← load inp
  let lateRs := (overdue s).qsort (fun a b =>
    if a.atTime.le b.atTime && b.atTime.le a.atTime then a.id < b.id else a.atTime.le b.atTime)
  return lateRs.map (fun r =>
    let branches := (s.staged.rows.filter (cell s.staged · "ruling" == r.id)).map (cell s.staged · "branch")
      |>.toList.eraseDups
    let stagedNote := if branches.isEmpty then "; not staged" else s!"; staged on {String.intercalate ", " branches}"
    finding "ruling_late" r.id s!"{r.id}: not an event on private main {takeStr s.main 7} within {s.limit} min{stagedNote}")

-- strftime retains the ruling's recorded offset (legacy PST dates are normalized at load).
def fmt (r : Ruling) : String := Id.run do
  let chars := r.whenText.toList.toArray
  let sub := fun a b => String.ofList (chars.extract a b).toList
  let mo := (sub 5 7).toNat?.getD 0
  let month := #["", "Jan", "Feb", "Mar", "Apr", "May", "Jun", "Jul", "Aug", "Sep", "Oct", "Nov", "Dec"][mo]!
  return s!"{sub 8 10} {month} {sub 11 16}"

private def roundEven (num : Int) (den : Nat) : Int :=
  let q := num.natAbs / den
  let rem := num.natAbs % den
  let rounded := q + (if rem*2 > den || (rem*2 == den && q%2 == 1) then 1 else 0)
  if num < 0 then -(rounded : Int) else rounded

def ago (now past : Instant) : String :=
  let digits := max now.fractionDigits past.fractionDigits
  let scale : Nat := 10^digits
  let num : Int := (now.secs-past.secs)*(Int.ofNat scale) +
    Int.ofNat (now.nanos*10^(digits-now.fractionDigits)) - Int.ofNat (past.nanos*10^(digits-past.fractionDigits))
  if num < Int.ofNat (120*60*scale) then s!"{roundEven num (60*scale)} min"
  else
    let days := num >= Int.ofNat (2880*60*scale)
    let tenths := (roundEven (num*10) ((if days then 86400 else 3600)*scale)).toNat
    s!"{tenths/10}.{tenths%10} {if days then "d" else "h"}"

def summary (s : State) : String := Id.run do
  let ms := (missing s).qsort (fun a b => if a.atTime.le b.atTime && b.atTime.le a.atTime then a.id < b.id else a.atTime.le b.atTime)
  if ms.isEmpty then return s!"record-lag: OK every one of {s.total} rulings is an event on private main {takeStr s.main 7}"
  let oldest := ms[0]!
  let newest := ms[ms.size - 1]!
  let ns := overdue s |>.size
  let staged := ms.filter (fun r => s.staged.rows.any (fun row => cell s.staged row "ruling" == r.id))
  let age := ago s.now oldest.atTime
  return s!"record-lag: {if ns == 0 then "OK" else "FAIL"} {ms.size} of {s.total} rulings are not events on private main {takeStr s.main 7}; {ns} older than {s.limit} min; oldest {oldest.id} ({fmt oldest}, {age} behind), newest {newest.id} ({fmt newest}); staged on unlanded branches {staged.size}"

def legacySummary (inp : CoreIn) (_out : CoreOut) : IO String := do
  match ← (load inp).run with | .ok s => return summary s | .error _ => return "record-lag: FAIL input error"

def legacyLines (inp : CoreIn) (_out : CoreOut) : IO (Array String) := do
  match ← (load inp).run with
  | .error f => return #[f.msg, "record-lag: FAIL input error"]
  | .ok s =>
    let mut ls := #[summary s]
    let branches := (s.staged.rows.map (cell s.staged · "branch")).toList.eraseDups.toArray
    for branch in branches do
      let ids := (s.staged.rows.filter (cell s.staged · "branch" == branch)).map (cell s.staged · "ruling") |>.toList.eraseDups.toArray
      ls := ls.push s!"  staged {branch}: {ids.size} ruling events (newest {(ids.qsort rulingLess).back!})"
    let ids := (overdue s).qsort (fun a b => a.atTime.le b.atTime) |>.map (·.id)
    if !ids.isEmpty then ls := ls.push ("  oldest late: " ++ String.intercalate ", " (ids.toList.take 5) ++ if ids.size > 5 then " ..." else "")
    let ns := (missing s).filter (fun r => !s.staged.rows.any (cell s.staged · "ruling" == r.id)) |>.map (·.id) |>.qsort rulingLess
    if !ns.isEmpty then ls := ls.push s!"  not staged anywhere: {ns.size}: {ns[0]!} to {ns.back!}"
    return ls

/-! ## Adapter -/
def control : Control := {
  id := "P02", family := "process", scope := "global", control := "Every ruling an event on private main within the ruled limit"
  redWhen := "a ruling late", upstream := "P01", release := "all"
  edges := #[{ id := "record_lag", fromPats := #["process", "policy", "evaluation"], toPat := "process-ok", check := "record_lag", status := .built, order := 1410 }]
  routes := #[{ check := "record_lag", clean := "testdata/chain/P02/clean", plant := "testdata/chain/P02/plant-ruling_late", target := "process-ok", key := "ruling_late:R903" }]
  plants := #[
    { check := "record_lag", fixture := "testdata/chain/P02/plant-at_missing", target := "process-ok", key := "input_missing:--at" },
    { check := "record_lag", fixture := "testdata/chain/P02/plant-capture_time_mismatch", target := "process-ok", key := "capture_time_mismatch:evidence/process/p02/CAPTURE.toml" },
    { check := "record_lag", fixture := "testdata/chain/P02/plant-evidence_absent", target := "process-ok", key := "input_missing:--evidence" },
    { check := "record_lag", fixture := "testdata/chain/P02/plant-input_empty", target := "process-ok", key := "input_empty:evidence/process/p02/main-events.jsonl" },
    { check := "record_lag", fixture := "testdata/chain/P02/plant-input_malformed", target := "process-ok", key := "input_malformed:evidence/process/p02/main-events.jsonl" },
    { check := "record_lag", fixture := "testdata/chain/P02/plant-input_missing", target := "process-ok", key := "input_missing:evidence/process/p02/main-events.jsonl" },
    { check := "record_lag", fixture := "testdata/chain/P02/plant-input_unreadable", target := "process-ok", key := "input_unreadable:evidence/process/p02/main-events.jsonl" },
    { check := "record_lag", fixture := "testdata/chain/P02/plant-main_sha", target := "process-ok", key := "input_malformed:evidence/process/p02/main.sha" },
    { check := "record_lag", fixture := "testdata/chain/P02/plant-policy_missing", target := "process-ok", key := "input_missing:policy/PROCESS.toml" },
    { check := "record_lag", fixture := "testdata/chain/P02/plant-reordered", target := "process-ok", key := "ruling_late:R903" },
    { check := "record_lag", fixture := "testdata/chain/P02/plant-staged", target := "process-ok", key := "ruling_late:R903" }
  ]
  inputs := #["--evidence:process/p02", "--policy:PROCESS.toml", "--at"]
  causes := #["ruling_late", "capture_time_mismatch"]
  cores := #[("record_lag", .global core)]
  legacySummary? := some legacySummary }
end V1.Controls.P02
