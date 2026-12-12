import V1.Controls.Core
import V1.CarryList

/-!
# The carry (R765.7): a control's release review carried past the tag, by name

R765.7: a control is carried past the tag only on the owner's word by name, as a reviewed step changing its release
field. The names are data, `V1/CarryList.lean`, one line per control (id, ruling, reason); nothing else differs between
two lists. A listed control keeps its own file unchanged; `V1.Controls.allControls` gives it release `after-tag`, so
`chain/CONTROLS.toml` holds that release with `carried_by` and `carry_reason` lines.

What a carry changes, and what it does not:
- a carried control is still proved PRESENT, its checks still run in the chain and must be called (X10's `absent`,
  `UNRUN` and `never_called` hold `after-tag` as they hold `v1` and `all`; Release.lean the same);
- only the review conditions skip it: X23 and X24 (X10's `reviewFindings`) and E15 (P05's `review_gate`);
- every carried control is printed by name in the controls lines (`CARRIED <id> ...`) and in P05's lines, and its
  release is bound into the controls digest (`control|<id>|after-tag|...`) the decision names;
- refused (fail closed): a listed name that is not a control, named twice, carried from a release other than `v1` or
  `all`, without the ruling `R765.7`, or without a reason of record (`lint`: the controls proof's bad input); a carried
  control that holds a valid review row on its current bytes (X10: the carry is not needed); a carry list that differs
  from the registry's marks either way (X10: `release = mark = "after-tag"`, `v1_disposition = "marked"`,
  `mark_by = "R765.7"`). -/

namespace V1.Carry

/-- The release a carried control holds in `chain/CONTROLS.toml`, the controls report and the registry. -/
def carryRelease : String := "after-tag"

/-- The one ruling a carry may name (R765.7). -/
def carryRuling : String := "R765.7"

/-- The two reasons of record. The second is for a control whose review of its final bytes found holes that are still
    open: carried all the same, and listed apart so it is never read as merely unread (R839: say the state plainly). -/
def reasonUnreviewed : String := "no other-family review of final bytes at the tag; carried to after the tag"
def reasonFindings : String :=
  "the other-family review of final bytes found holes (FINDINGS), still open; carried to after the tag"
def reasons : Array String := #[reasonUnreviewed, reasonFindings]

structure Entry where
  id : String
  ruling : String
  reason : String
  deriving Repr, BEq, Inhabited

def entries : Array Entry := carryList.map fun (i, r, w) => { id := i, ruling := r, reason := w }

/-- The list's line for a control id, if it is listed. -/
def entry? (id : String) : Option Entry := entries.find? (·.id == id)

/-- Known release values a control file may declare itself (never `carryRelease`). -/
def rawReleases : Array String := #["v1", "all", "v2", "v3", "none"]

/-- The unique valid carry-list entry for `id`: named once in `es`, with `carryRuling` and a reason of record. -/
def validEntry? (es : Array Entry) (id : String) : Option Entry := do
  let ms := es.filter (·.id == id)
  guard (ms.size == 1)
  let e ← ms[0]?
  guard (e.ruling == carryRuling && reasons.contains e.reason)
  return e

/-- Apply an explicit carry list: only a `v1` or `all` control with a unique valid entry becomes `carryRelease`. -/
def applyEntries (es : Array Entry) (cs : Array V1.Controls.Control) : Array V1.Controls.Control :=
  cs.map fun c =>
    if (c.release == "v1" || c.release == "all") && (validEntry? es c.id).isSome then
      { c with release := carryRelease }
    else c

/-- The controls with the list applied: each validly listed `v1`/`all` control's release becomes `carryRelease`; nothing else changes. -/
def apply (cs : Array V1.Controls.Control) : Array V1.Controls.Control :=
  applyEntries entries cs

/-- The list's faults against the controls as their own files declare them (`(id, release)`, before `apply`). Empty
    when every line names one control once, carried from `v1` or `all`, with `R765.7` and a reason of record, and no
    control file declares the carry release or an unknown release itself. -/
def lintEntries (es : Array Entry) (ctrls : Array (String × String)) : Array String := Id.run do
  let mut errs : Array String := #[]
  let mut seen : Array String := #[]
  for e in es do
    if seen.contains e.id then errs := errs.push s!"carry: {e.id} is named twice"
    seen := seen.push e.id
    match ctrls.find? (·.1 == e.id) with
    | none => errs := errs.push s!"carry: {e.id} is not a control"
    | some (_, rel) =>
      if rel != "v1" && rel != "all" then
        errs := errs.push s!"carry: {e.id} declares release '{rel}' in its own file, not v1 or all"
    if e.ruling != carryRuling then
      errs := errs.push s!"carry: {e.id} names ruling '{e.ruling}', not {carryRuling}"
    if !reasons.contains e.reason then
      errs := errs.push s!"carry: {e.id} gives no reason of record"
  -- Only the list carries: a control file that declares the carry release itself would skip its review unnamed.
  for (id, rel) in ctrls do
    if rel == carryRelease then
      errs := errs.push s!"carry: {id} declares release '{carryRelease}' in its own file; only the carry list carries"
    else if !rawReleases.contains rel then
      errs := errs.push s!"carry: {id} declares unknown release '{rel}' in its own file"
  return errs

/-- `lintEntries` on the list itself. -/
def lint (ctrls : Array (String × String)) : Array String := lintEntries entries ctrls

/-- Validate carried rows (`(id, release, carriedBy, carryReason)`) against `es` and format the `CARRIED` output
    lines. Refuses any `after-tag` row not uniquely listed with `carryRuling` and its exact recorded reason. -/
def carriedLines (es : Array Entry) (ctrls : Array (String × String × String × String)) :
    Except (Array String) (Array String) := Id.run do
  let mut errs : Array String := #[]
  let mut out : Array String := #[]
  let mut count := 0
  for (id, rel, byRuling, why) in ctrls do
    if rel != carryRelease then continue
    count := count + 1
    match validEntry? es id with
    | none =>
      errs := errs.push s!"carry: {id} declares release '{rel}', but is not uniquely listed on V1/CarryList.lean with {carryRuling} and a reason of record"
    | some e =>
      if byRuling != carryRuling then
        errs := errs.push s!"carry: {id} has carried_by '{byRuling}', expected {carryRuling}"
      else if why != e.reason then
        errs := errs.push s!"carry: {id} has carry_reason '{why}', expected its V1/CarryList.lean reason"
      else
        out := out.push s!"CARRIED {id} release {rel} ({byRuling}): {why}"
  if !errs.isEmpty then return .error errs
  if count > 0 then
    out := out.push s!"carried: {count} of {ctrls.size} controls carried past the tag ({carryRuling}): their review is no release condition; PRESENT and calls still judged"
  return .ok out

end V1.Carry
