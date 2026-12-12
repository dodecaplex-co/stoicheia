import V1.Common
import V1.Controls.Core
import V1.Controls.Adapt
import V1.Controls.E05
import V1.Controls.E06
-- C1 (I1 re-cut, gofaster5 F1): the one-way route check, from Checks.lean's C1 import
import V1.Chain.Route

/-!
# E07: route label honest: euclid only with no departure and E05 and E06 green; modified is accepted

Tier `lean` (unit). Composes `E05.evalListedFindings` (C1: the record's listed departures discharged) and
`E06.evalFindings`. Adapted from FIX6C `V1/Chain/Checks.lean` (`checkRecordRoute`); C1 (I0 step 06, re-cut
here by I1) makes the route one way: `routeFindings` (`V1/Chain/Route.lean`). S5 review E07 F1, F2 and cross-cutting
guards: `control`, `redWhen` and the edge's note say that one-way rule (R603.1) with no departure naming; declared
inputs (`review/I/NN.toml` and `Elements/BookI/PropNN.lean`) are guarded against symlinks, FIFOs and absent/empty/bad
TOML with `input_*` causes while leaving missing/unknown `[route].kind` to `routeFindings` (`route_kind`), and
`splitTimeouts` separates prerequisite timeouts into `CoreOut.timeouts`.
-/

namespace V1.Controls.E07

open V1.Chain
open V1.Controls

/-! ## Core -/

/-- Resolve the supplied root, then refuse links and special files below it before reading
    (S5 cross-cutting input guard: missing -> `input_missing`, symlink/FIFO/non-regular/non-UTF-8 ->
    `input_unreadable`, zero-byte -> `input_empty`). -/
private def readInput (inp : CoreIn) (rel : String) : IO (Except Finding String) := do
  try
    let mut p ← IO.FS.realPath inp.tree
    let parts := (rel.splitOn "/").toArray
    for i in [:parts.size] do
      p := p / parts[i]!
      let m ← try p.symlinkMetadata catch e =>
        if (match e with | .noFileOrDirectory .. => true | _ => false) then
          return .error (inputMissing rel s!"missing {rel}")
        return .error (inputUnreadable rel s!"{rel}: cannot inspect path")
      if m.type == .symlink || (i + 1 < parts.size && m.type != .dir) ||
          (i + 1 == parts.size && m.type != .file) then
        return .error (inputUnreadable rel s!"{rel}: symlink or nonregular input")
    match ← readUtf8File p with
    | .error e => return .error (inputUnreadable rel s!"{rel}: {e}")
    | .ok txt =>
      if txt.isEmpty then return .error (inputEmpty rel s!"{rel}: empty input")
      return .ok txt
  catch e =>
    if (match e with | .noFileOrDirectory .. => true | _ => false) then
      return .error (inputMissing rel s!"missing {rel}")
    return .error (inputUnreadable rel s!"{rel}: cannot inspect root")

/-- S5 timeout separation (BUILD-RULES 6): carry `timeout:<step>` entries in `CoreOut.timeouts`
    beside independent findings, never inside `findings`. -/
private def splitTimeouts (fs : Array Finding) : CoreOut :=
  let isTimeout := fun (f : Finding) => f.key.startsWith "timeout:"
  {
    findings := fs.filter (!isTimeout ·)
    timeouts := (CoreOut.ofLegacy (fs.filter isTimeout)).timeouts
  }

/-- Read `review/I/NN.toml` fail closed with `input_*` causes, leaving `[route]` and `[route].kind`
    validation to `routeFindings` so missing or unknown route kinds still emit `route_kind`. -/
private def readRecord (inp : CoreIn) (rel : String) : IO (Except Finding Base.Value) := do
  let txt ← match ← readInput inp rel with
    | .error err => return .error err
    | .ok s => pure s
  if (trimStr txt).isEmpty then
    return .error (inputEmpty rel s!"{rel}: empty review record")
  let doc ← match parseTomlStr txt with
    | .error e => return .error (inputMalformed rel s!"{rel}: {e}")
    | .ok d => pure d
  if (valDict? doc).all (·.isEmpty) then
    return .error (inputEmpty rel s!"{rel}: no table or key, comments alone")
  return .ok doc

structure Facts where
  e05 : E05.Facts
  e06 : E06.Facts

private def isPrereqFailureKey (k : String) : Bool :=
  inputCauses.contains (keyCause k) || k == "unit" || k == "meta" || k == "meta_exclusive" || k == "elab" ||
  k == "env_audit" || k == "read_lean" || k == "read_lemma" || k == "scan" ||
  k == "scan_lemma" || k == "missing_prop" || k == "timeout" ||
  k.startsWith "build:" || k.startsWith "timeout:"

private def inputFailWithTimeouts (f : Facts) (u : BookIUnit) (err : Finding) : CoreOut := Id.run do
  let expectedMod := unitExpectedMod u
  let mut fs := #[err]
  if f.e05.timedOutMods.contains expectedMod || f.e06.timedOutMods.contains expectedMod then
    fs := fs.push { key := s!"timeout:build:{expectedMod}", msg := s!"timeout: {expectedMod} build exceeded time limit" }
  if f.e05.envAuditTimedOut || f.e06.envAuditTimedOut then
    fs := fs.push { key := "timeout:env_audit", msg := "timeout: chain env probe exceeded time limit" }
  return splitTimeouts fs

def core (inp : CoreIn) (f : Facts) (u : BookIUnit) : IO CoreOut := do
  let nn := pad2 u.num
  let recRel := s!"review/I/{nn}.toml"
  let recDoc ← match ← readRecord inp recRel with
    | .ok d => pure d
    | .error err => return inputFailWithTimeouts f u err
  match ← readInput inp s!"Elements/BookI/Prop{nn}.lean" with
  | .error err => return inputFailWithTimeouts f u err
  | .ok _ => pure ()
  let e05Fs ← E05.evalListedFindings inp f.e05 u
  let e06Fs ← E06.evalFindings inp f.e06 u
  let prereqErrs := (e05Fs ++ e06Fs).filter (fun f => isPrereqFailureKey f.key)
  if !prereqErrs.isEmpty then
    return splitTimeouts prereqErrs
  return splitTimeouts (routeFindings recDoc u recRel e05Fs e06Fs)

private def e07Causes : Array String := #[
  "read_rec", "toml", "unit", "meta", "meta_exclusive", "elab", "env_audit",
  "read_lean", "read_lemma", "scan", "scan_lemma", "missing_prop", "build",
  "route_modified", "route_euclid",
  -- C1 (I1 re-cut): routeFindings' two malformed-record causes
  "route_kind", "route_malformed"
]

def control : Control := {
  id := "E07"
  family := "edition"
  scope := "unit"
  control := "Route label honest: euclid only with no departure and E05 and E06 green; modified is accepted"
  redWhen := "a euclid route with listed citation departures, a length reason, a different passage, or E05 (its listed departures discharged) or E06 red; a route kind not euclid or modified; a malformed length_reason or passage"
  upstream := "E05 E06"
  release := "v1"
  note := "Round 7 addendum: [route].kind agreement with E05 and E06"
  edges := #[{
    id := "record_route"
    fromPats := #["proof:u"]
    toPat := "record:u"
    check := "record_route"
    status := .built
    order := 140
    note := "E07: review/I/NN.toml [route].kind is 'euclid' only if it lists no citation departure, length reason or different passage and proof_citations (its listed departures discharged) and proof_length are green; 'modified' is accepted (one way, R603.1)"
  }]
  routes := #[{
    check := "record_route"
    clean := "testdata/chain/clean"
    plant := "testdata/chain/bad-record-route"
    target := "record:I.1"
    key := "route_euclid:I.1"
    keyPrefix := "route_euclid:"
  }]
  inputs := #["Elements/BookI/PropNN.lean", "review/I/NN.toml"]
  causes := e07Causes
  legacyCauses := e07Causes
}

end V1.Controls.E07

/-! ## Adapter -/

namespace V1.Controls.E07

open V1.Chain
open V1.Controls

def facts (ctx : ChainCtx) (u : BookIUnit) : Facts := {
  e05 := E05.facts ctx u
  e06 := E06.facts ctx u
}

def checks : Array (String × EdgeCheckFn) := #[
  ("record_route", leanUnitAdapter core facts)
]

end V1.Controls.E07

namespace V1.Chain

def checkRecordRoute : EdgeCheckFn :=
  V1.Controls.leanUnitAdapter V1.Controls.E07.core V1.Controls.E07.facts

end V1.Chain
