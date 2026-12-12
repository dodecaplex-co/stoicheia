import V1.Common
import V1.Prove
import V1.Controls.Core
import V1.Controls.Adapt

/-!
# E09: facts.json is a fresh build of the Lean

Owns two tier-`lean` edges:
- `facts_global` (global, order 80)
- `facts_match` (unit, order 90)

Moved verbatim from FIX6C `V1/Chain/Checks.lean` (`checkFactsMatch`, `checkFactsGlobal`).

s5-smallest-e (S5 b01 review, astra): both cores read `facts.json` and `Certificate/Facts.lean` first and fail closed
(`readTreeInput`; a committed file that does not parse is `input_malformed:facts.json`); an `attached` that is not a
list of strings is `attached_malformed`, a facts document with no proposition for a tree with units
`empty_propositions`; a JSON-derived anchor with an empty segment is hashed (`segSafe`). Not decided here: whether
deleting a planted extra entry is a cure (the bytes it restores are the clean fixture's).

s5-w2-e (S5 wave 2, the r44 reads): every compared entry's `attached` is held to the rule (an attached entry's in
`facts_match`, an entry no unit compares in `facts_global`), not only the unit's own; an anchor with a segment `E09`
is hashed too; a timeout the facts hold stays beside an input finding.
-/

namespace V1.Controls.E09

open V1.Chain
open V1.Controls

/-! ## Core -/

structure MatchFacts where
  buildTimedOut : Bool
  factsOutcome : StepOutcome
  freshFacts? : Option Base.Value
  committedFacts? : Option Base.Value
  committedFactsErr? : Option String
  freshByRef : Std.HashMap String Base.Value
  committedByRef : Std.HashMap String Base.Value
  freshFactsDupRefs : Array String
  committedFactsDupRefs : Array String

structure GlobalFacts where
  buildTimedOut : Bool
  factsOutcome : StepOutcome
  freshFacts? : Option Base.Value
  committedFacts? : Option Base.Value
  committedFactsErr? : Option String
  freshFactsDupRefs : Array String
  freshFactsBadEntries : Nat
  committedFactsDupRefs : Array String
  committedFactsBadEntries : Nat
  freshByRef : Std.HashMap String Base.Value
  committedByRef : Std.HashMap String Base.Value

private def jsonEqual (a b : Base.Value) : Bool :=
  match cjBytes a, cjBytes b with
  | .ok ba, .ok bb => ba == bb
  | _, _ => false

private def diffJsonDictKeys (a b : Base.Value) : Array String := Id.run do
  let pa := (valDict? a).getD #[]
  let pb := (valDict? b).getD #[]
  let mut ma : Std.HashMap String Base.Value := {}
  let mut mb : Std.HashMap String Base.Value := {}
  let mut ks : Std.HashSet String := {}
  for (k, v) in pa do ma := ma.insert k v; ks := ks.insert k
  for (k, v) in pb do mb := mb.insert k v; ks := ks.insert k
  let mut diffs : Array String := #[]
  for k in sortStrs ks.toArray do
    let eq := match ma[k]?, mb[k]? with
      | some va, some vb => jsonEqual va vb
      | _, _ => false
    if !eq then diffs := diffs.push k
  return diffs

/-- S5 fix loop (s5-smallest-e; the same reader in E01, E03, E06, E09, E12, E16, E17 and X05, the shared layer being
    outside the step): a declared tree input, read fail closed. Absent → `input_missing:<rel>`; a symlink at any
    component below the tree root, a non-directory on the way, or a last entry that is not a regular file (a FIFO, a
    device) → `input_unreadable:<rel>`, never opened; invalid UTF-8 or a short read → `input_unreadable:<rel>`; over
    `limit` bytes, or a carriage return when `noCR` → `input_malformed:<rel>`; empty or blank → `input_empty:<rel>`.
    The root itself may be an alias: the walk starts from its real path (as `readOutside` does). -/
private def readTreeInput (tree : System.FilePath) (rel : String) (noCR : Bool := false)
    (limit : Nat := 16777216) : IO (Except Finding String) := do
  if rel.isEmpty || (System.FilePath.mk rel).isAbsolute || rel.contains '\\' || rel.contains '\x00' ||
      (rel.splitOn "/").any (fun s => s.isEmpty || s == "." || s == "..") then
    return .error (inputUnreadable rel s!"{rel}: not a canonical tree path")
  try
    let mut p ← IO.FS.realPath tree
    let parts := (rel.splitOn "/").toArray
    let mut size := 0
    for i in [:parts.size] do
      p := p / parts[i]!
      let m ← try p.symlinkMetadata catch e =>
        match e with
        | .noFileOrDirectory .. => return .error (inputMissing rel s!"missing {rel}")
        | _ => return .error (inputUnreadable rel s!"{rel}: cannot stat")
      if m.type == .symlink then return .error (inputUnreadable rel s!"{rel}: a symlink on its path")
      if i + 1 < parts.size then
        if m.type != .dir then return .error (inputUnreadable rel s!"{rel}: a non-directory on its path")
      else
        if m.type != .file then return .error (inputUnreadable rel s!"{rel}: not a regular file")
        size := m.byteSize.toNat
    if size > limit then return .error (inputMalformed rel s!"{rel}: over {limit} bytes")
    let bytes ← IO.FS.withFile p .read fun h => h.read (size + 1).toUSize
    if bytes.size != size then return .error (inputUnreadable rel s!"{rel}: short or changed read")
    let some txt := String.fromUTF8? bytes | return .error (inputUnreadable rel s!"{rel}: invalid UTF-8")
    if noCR && txt.contains '\r' then return .error (inputMalformed rel s!"carriage return in {rel}")
    if (trimStr txt).isEmpty then return .error (inputEmpty rel s!"{rel}: empty")
    return .ok txt
  catch e =>
    match e with
    | .noFileOrDirectory .. => return .error (inputMissing rel s!"missing {rel}")
    | _ => return .error (inputUnreadable rel s!"{rel}: unreadable")

/-- s5-smallest-e (S5 E09 F5): a JSON-derived anchor with an empty segment (a property named `""`, a ref `a::b`)
    is its tagged hash instead, never an empty key segment. s5-w2-e (S5 wave 2, E09 hole 1): so is one with a segment
    equal to the control id (a property or ref `E09`). -/
private def segSafe (s : String) : String :=
  if s.isEmpty || (s.splitOn ":").any (fun seg => seg.isEmpty || seg == "E09") then hashAnchor s else s

/-- s5-w2-e (S5 wave 2, E09 hole 3): the timeouts the facts already hold (the lake build, the facts step), kept beside
    an input finding: a missing input is red, and a known timeout is not lost with it. -/
private def knownTimeouts (buildTimedOut : Bool) (factsOutcome : StepOutcome) : Array StepTimeout := Id.run do
  let mut ts : Array StepTimeout := #[]
  if buildTimedOut then
    ts := (CoreOut.ofTimeout "build" "timeout: lake build exceeded time limit").timeouts
  if let .timeout step msg := factsOutcome then
    if !(ts.any fun t => t.step == step) then
      ts := ts ++ (CoreOut.ofTimeout step msg).timeouts
  return ts

/-- s5-smallest-e (S5 E09 F2): the two declared inputs, read first and fail closed: `facts.json` and
    `Certificate/Facts.lean` absent, unreadable (a symlink on the path, a FIFO), or empty are `input_*` on their path,
    not `missing_facts_json` or a build failure; a committed `facts.json` that does not parse is `input_malformed`. -/
private def declaredInputErrs (inp : CoreIn) (committedFacts? : Option Base.Value) (committedFactsErr? : Option String) :
    IO (Array Finding) := do
  let mut errs : Array Finding := #[]
  match ← readTreeInput inp.tree "facts.json" with
  | .error e => errs := errs.push e
  | .ok _ =>
    if committedFacts?.isNone then
      errs := errs.push (inputMalformed "facts.json" (committedFactsErr?.getD "facts.json does not parse"))
  if let .error e ← readTreeInput inp.tree "Certificate/Facts.lean" (noCR := true) then errs := errs.push e
  return errs

/-- s5-smallest-e (S5 E09 F1): an entry's `attached`, when present, must be a list of strings: a scalar, a table or a
    list holding a non-string no longer reads as "attaches nothing". -/
private def attachedMalformed (m : Std.HashMap String Base.Value) (ref : String) : Bool :=
  match m[ref]? >>= fun ent => valField? ent "attached" with
  | none => false
  | some v =>
    match valList? v with
    | none => true
    | some xs => xs.any fun x => (valStr? x).isNone

private def unitFactsRefs (u : BookIUnit) (freshByRef committedByRef : Std.HashMap String Base.Value) : Array String := Id.run do
  let attachedRefs := fun (m : Std.HashMap String Base.Value) =>
    match m[u.short]? with
    | some ent => #[u.short] ++ ((valField? ent "attached" >>= valList?).getD #[] |>.filterMap valStr?)
    | none => #[u.short]
  let mut refOrder := attachedRefs freshByRef
  for r in attachedRefs committedByRef do
    if !refOrder.contains r then refOrder := refOrder.push r
  return refOrder

/-- s5-w2-e (S5 wave 2, E09 hole 2): the refs, of those given, whose entry on a side holds a malformed `attached`. -/
private def malformedAttachedRefs (m : Std.HashMap String Base.Value) (refs : Array String) : Array String :=
  refs.filter (attachedMalformed m)

def factsMatchCore (inp : CoreIn) (f : MatchFacts) (u : BookIUnit) : IO CoreOut := do
  let inErrs ← declaredInputErrs inp f.committedFacts? f.committedFactsErr?
  if !inErrs.isEmpty then return { findings := inErrs, timeouts := knownTimeouts f.buildTimedOut f.factsOutcome }
  if f.buildTimedOut then
    return { timeouts := knownTimeouts f.buildTimedOut f.factsOutcome }
  match f.factsOutcome, f.freshFacts? with
  | .timeout step msg, _ => return CoreOut.ofTimeout step msg
  | .fail msg, _ => return CoreOut.ofFindings #[{ key := "facts_build", msg := s!"Certificate/Facts.lean failed: {msg}" }]
  | .pass, none => return CoreOut.ofFindings #[{ key := "facts_build", msg := "Certificate/Facts.lean produced no parsed facts" }]
  | .pass, some _ => pure ()

  let mut fs : Array Finding := #[]
  let refOrder := unitFactsRefs u f.freshByRef f.committedByRef
  -- s5-w2-e (S5 wave 2, E09 hole 2): every entry the unit compares (its own and those it attaches) is held to the
  -- rule, not only the unit's own: an attached entry's `attached = 7` on both sides is malformed, never equal.
  let freshBad := malformedAttachedRefs f.freshByRef refOrder
  if !freshBad.isEmpty then
    fs := fs.push { key := "attached_malformed:fresh", msg := s!"fresh Certificate/Facts.lean entry {String.intercalate ", " freshBad.toList}: 'attached' is not a list of strings" }
  let commBad := malformedAttachedRefs f.committedByRef refOrder
  if !commBad.isEmpty then
    fs := fs.push { key := "attached_malformed:committed", msg := s!"committed facts.json entry {String.intercalate ", " commBad.toList}: 'attached' is not a list of strings" }
  let mut ownSet : Std.HashSet String := {}
  for r in refOrder do ownSet := ownSet.insert r

  for dup in f.freshFactsDupRefs do
    if ownSet.contains dup then
      fs := fs.push { key := s!"dup_fresh:{segSafe dup}", msg := s!"fresh Certificate/Facts.lean has duplicate ref {dup}" }
  for dup in f.committedFactsDupRefs do
    if ownSet.contains dup then
      fs := fs.push { key := s!"dup_committed:{segSafe dup}", msg := s!"committed facts.json has duplicate ref {dup}" }

  for r in refOrder do
    match f.freshByRef[r]?, f.committedByRef[r]? with
    | none, none =>
      fs := fs.push { key := s!"missing:{segSafe r}", msg := s!"missing entry {r} in facts.json" }
    | some _, none =>
      fs := fs.push { key := s!"missing_committed:{segSafe r}", msg := s!"stale facts.json: missing entry {r}" }
    | none, some _ =>
      fs := fs.push { key := s!"extra_committed:{segSafe r}", msg := s!"stale facts.json: extra entry {r}" }
    | some fv, some cv =>
      if !jsonEqual fv cv then
        let dKeys := diffJsonDictKeys fv cv
        let detail := if dKeys.isEmpty then "value differs" else String.intercalate ", " dKeys.toList
        fs := fs.push { key := s!"entry:{segSafe r}", msg := s!"facts.json entry {r} differs from Certificate/Facts.lean ({detail})" }

  return CoreOut.ofLegacy fs

def factsGlobalCore (inp : CoreIn) (f : GlobalFacts) : IO CoreOut := do
  let inErrs ← declaredInputErrs inp f.committedFacts? f.committedFactsErr?
  if !inErrs.isEmpty then return { findings := inErrs, timeouts := knownTimeouts f.buildTimedOut f.factsOutcome }
  if f.buildTimedOut then
    return { timeouts := knownTimeouts f.buildTimedOut f.factsOutcome }
  match f.factsOutcome, f.freshFacts? with
  | .timeout step msg, _ => return CoreOut.ofTimeout step msg
  | .fail msg, _ => return CoreOut.ofFindings #[{ key := "facts_build", msg := s!"Certificate/Facts.lean failed: {msg}" }]
  | .pass, none => return CoreOut.ofFindings #[{ key := "facts_build", msg := "Certificate/Facts.lean produced no parsed facts" }]
  | .pass, some _ => pure ()
  let some freshDoc := f.freshFacts? | return CoreOut.ofFindings #[{ key := "facts_build", msg := "missing fresh facts" }]
  let some commDoc := f.committedFacts? | return CoreOut.ofFindings #[inputMalformed "facts.json" "facts.json does not parse"]

  let mut fs : Array Finding := #[]
  for dup in f.freshFactsDupRefs do
    fs := fs.push { key := s!"dup_fresh:{segSafe dup}", msg := s!"fresh Certificate/Facts.lean has duplicate ref {dup}" }
  if f.freshFactsBadEntries > 0 then
    fs := fs.push { key := "bad_fresh_entries", msg := s!"fresh Certificate/Facts.lean has {f.freshFactsBadEntries} malformed entries" }
  for dup in f.committedFactsDupRefs do
    fs := fs.push { key := s!"dup_committed:{segSafe dup}", msg := s!"committed facts.json has duplicate ref {dup}" }
  if f.committedFactsBadEntries > 0 then
    fs := fs.push { key := "bad_committed_entries", msg := s!"committed facts.json has {f.committedFactsBadEntries} malformed entries" }
  -- s5-smallest-e (S5 E09 F1): a tree with units whose facts hold no proposition at all is not a match of nothing.
  if !inp.units.isEmpty then
    for (side, doc, what) in [("fresh", freshDoc, "fresh Certificate/Facts.lean"), ("committed", commDoc, "committed facts.json")] do
      if ((valField? doc "propositions" >>= valList?).map (·.isEmpty)) == some true then
        fs := fs.push { key := s!"empty_propositions:{side}", msg := s!"{what} lists no proposition for a tree of {inp.units.size} units" }

  let mut ownedByUnits : Std.HashSet String := {}
  for u in inp.units do
    for r in unitFactsRefs u f.freshByRef f.committedByRef do
      ownedByUnits := ownedByUnits.insert r

  let mut allRefs : Std.HashSet String := {}
  for (r, _) in f.freshByRef.toList do allRefs := allRefs.insert r
  for (r, _) in f.committedByRef.toList do allRefs := allRefs.insert r
  -- s5-w2-e (S5 wave 2, E09 hole 2): an entry no unit compares is held to the `attached` rule here.
  let unowned := sortStrs (allRefs.toArray.filter (!ownedByUnits.contains ·))
  for (side, m, what) in [("fresh", f.freshByRef, "fresh Certificate/Facts.lean"), ("committed", f.committedByRef, "committed facts.json")] do
    let bad := malformedAttachedRefs m unowned
    if !bad.isEmpty then
      fs := fs.push { key := s!"attached_malformed:{side}", msg := s!"{what} entry {String.intercalate ", " bad.toList}: 'attached' is not a list of strings" }
  for r in sortStrs allRefs.toArray do
    if ownedByUnits.contains r then continue
    match f.freshByRef[r]?, f.committedByRef[r]? with
    | some _, none =>
      fs := fs.push { key := s!"global_missing_committed:{segSafe r}", msg := s!"stale facts.json: missing entry {r}" }
    | none, some _ =>
      fs := fs.push { key := s!"global_extra_committed:{segSafe r}", msg := s!"stale facts.json: extra entry {r}" }
    | some fv, some cv =>
      if !jsonEqual fv cv then
        let dKeys := diffJsonDictKeys fv cv
        let detail := if dKeys.isEmpty then "value differs" else String.intercalate ", " dKeys.toList
        fs := fs.push { key := s!"global_entry:{segSafe r}", msg := s!"facts.json entry {r} differs from Certificate/Facts.lean ({detail})" }
    | none, none => pure ()

  let fTop := (valDict? freshDoc).getD #[] |>.filter (fun p => p.1 != "propositions")
  let cTop := (valDict? commDoc).getD #[] |>.filter (fun p => p.1 != "propositions")
  let mut fTopMap : Std.HashMap String Base.Value := {}
  let mut cTopMap : Std.HashMap String Base.Value := {}
  let mut topKeys : Std.HashSet String := {}
  for (k, v) in fTop do fTopMap := fTopMap.insert k v; topKeys := topKeys.insert k
  for (k, v) in cTop do cTopMap := cTopMap.insert k v; topKeys := topKeys.insert k
  for k in sortStrs topKeys.toArray do
    let same := match fTopMap[k]?, cTopMap[k]? with
      | some a, some b => jsonEqual a b
      | _, _ => false
    if !same then
      fs := fs.push { key := s!"top:{segSafe k}", msg := s!"facts.json top-level '{k}' differs from Certificate/Facts.lean" }
  let fRefs := ((valField? freshDoc "propositions" >>= valList?).getD #[]).filterMap (fun e => valFieldStr? e "ref")
  let cRefs := ((valField? commDoc "propositions" >>= valList?).getD #[]).filterMap (fun e => valFieldStr? e "ref")
  -- Membership differences already have their own per-entry keys.
  if sortStrs fRefs == sortStrs cRefs && fRefs != cRefs then
    fs := fs.push { key := "propositions_order", msg := "facts.json propositions array order differs from Certificate/Facts.lean" }
  return CoreOut.ofLegacy fs

-- s5-smallest-e: `missing_facts_json` is gone (its cases are the implicit input causes); `attached_malformed` and
-- `empty_propositions` are new, so never legacy.
private def e09Causes : Array String := #[
  "facts_build", "dup_fresh", "dup_committed", "missing", "missing_committed",
  "extra_committed", "entry", "bad_fresh_entries", "bad_committed_entries",
  "global_missing_committed", "global_extra_committed", "global_entry", "top"
]

def control : Control := {
  id := "E09"
  family := "edition"
  scope := "unit"
  control := "facts.json is a fresh build of the Lean"
  redWhen := "any entry differs"
  upstream := "E04"
  release := "all"
  note := "Round 7: canonical JSON compare of committed facts.json vs fresh Facts.lean build (per-unit and shared global)"
  edges := #[
    { id := "facts_global", fromPats := #["foundations", "companions"], toPat := "facts",
      check := "facts_global", status := .built, order := 80,
      note := "Committed facts.json top-level metadata, duplicate/malformed entries, and unowned extra entries match fresh Facts.lean build" },
    { id := "facts_match", fromPats := #["proof:u", "companions"], toPat := "facts:u",
      check := "facts_match", status := .built, order := 90,
      note := "Committed facts.json matches a fresh Certificate/Facts.lean build for unit u's entry and the entries it attaches (top-level metadata is facts_global's)" }
  ]
  routes := #[
    { check := "facts_match", clean := "testdata/chain/clean", plant := "testdata/chain/bad-facts-match",
      target := "facts:I.1", key := "entry:I.1", keyPrefix := "entry:" },
    { check := "facts_global", clean := "testdata/chain/clean", plant := "testdata/chain/bad-facts-global",
      target := "facts", key := "global_extra_committed:I.99", keyPrefix := "global_extra_committed:" }
  ]
  inputs := #["facts.json", "Certificate/Facts.lean"]
  causes := e09Causes ++ #["attached_malformed", "empty_propositions", "propositions_order"]
  legacyCauses := e09Causes
}

end V1.Controls.E09

/-! ## Adapter -/

namespace V1.Controls.E09

open V1.Chain
open V1.Controls

def matchFacts (ctx : ChainCtx) (_u : BookIUnit) : MatchFacts := {
  buildTimedOut := ctx.buildTimedOut
  factsOutcome := ctx.factsOutcome
  freshFacts? := ctx.freshFacts?
  committedFacts? := ctx.committedFacts?
  committedFactsErr? := ctx.committedFactsErr?
  freshByRef := ctx.freshByRef
  committedByRef := ctx.committedByRef
  freshFactsDupRefs := ctx.freshFactsDupRefs
  committedFactsDupRefs := ctx.committedFactsDupRefs
}

def globalFacts (ctx : ChainCtx) : GlobalFacts := {
  buildTimedOut := ctx.buildTimedOut
  factsOutcome := ctx.factsOutcome
  freshFacts? := ctx.freshFacts?
  committedFacts? := ctx.committedFacts?
  committedFactsErr? := ctx.committedFactsErr?
  freshFactsDupRefs := ctx.freshFactsDupRefs
  freshFactsBadEntries := ctx.freshFactsBadEntries
  committedFactsDupRefs := ctx.committedFactsDupRefs
  committedFactsBadEntries := ctx.committedFactsBadEntries
  freshByRef := ctx.freshByRef
  committedByRef := ctx.committedByRef
}

def checks : Array (String × EdgeCheckFn) := #[
  ("facts_match", leanUnitAdapter factsMatchCore matchFacts),
  ("facts_global", leanGlobalAdapter factsGlobalCore globalFacts)
]

end V1.Controls.E09

namespace V1.Chain

def checkFactsMatch : EdgeCheckFn :=
  V1.Controls.leanUnitAdapter V1.Controls.E09.factsMatchCore V1.Controls.E09.matchFacts

def checkFactsGlobal : EdgeCheckFn :=
  V1.Controls.leanGlobalAdapter V1.Controls.E09.factsGlobalCore V1.Controls.E09.globalFacts

end V1.Chain
