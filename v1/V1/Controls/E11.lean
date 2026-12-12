import V1.Common
import V1.Prove
import V1.Agree
import V1.Controls.Core
import V1.Controls.Adapt
-- C1 (I1 re-cut, gofaster5 F1): Checks.lean's C1 import for E11
import V1.Chain.Carried

/-!
# E11: record passages true: a passage marked carried has a construction beneath

Tier `lean` (unit). Moved verbatim from FIX6C `V1/Chain/Checks.lean` (`checkRecordCarried`).
C1 (I0 step 06, re-cut here by I1): a carried attached porism or companion proved as its own theorem passes
(`carriedStandalone`, on four more copied fields).
-/

namespace V1.Controls.E11

open V1.Chain
open V1.Controls

/-! ## Core -/

structure Facts where
  timedOutMods : Std.HashSet String
  failedBuildMods : Std.HashMap String String
  builtModules : Array String
  envAuditTimedOut : Bool
  envAuditErr? : Option String
  propMetaMap : Std.HashMap Nat PropDeclMeta
  propElabMap : Std.HashMap Nat PropElabInfo
  freshByRef : Std.HashMap String Base.Value
  factsOutcome : StepOutcome
  existsDecls : Std.HashSet String
  -- C1 (I1 re-cut): what `carriedStandalone` reads, copied (no predicate in the adapter)
  theoremNames : Std.HashSet String
  envNames : Std.HashSet String
  entryWalked : Std.HashSet String
  entryBadAxioms : Std.HashMap String (Array String)

private def isPostulateName (s : String) : Bool :=
  ["Postulate1", "Postulate2", "Postulate3", "Postulate4", "Postulate5"].any fun p =>
    s == p || s == ("Elements." ++ p) || s == ("Elements.Tacit." ++ p)

private def isConstructionConst (existsDecls : Std.HashSet String) (propEntryNames : Std.HashSet String)
    (cname : String) : Bool :=
  isPostulateName cname || propEntryNames.contains cname || existsDecls.contains cname

private def runConstNames (elabInfo : PropElabInfo) (run : DashRun) : Array String :=
  linesConstNames elabInfo run.fileLineNums

def core (inp : CoreIn) (f : Facts) (u : BookIUnit) : IO CoreOut := do
  let pf : PropProofFacts := {
    timedOutMods := f.timedOutMods, failedBuildMods := f.failedBuildMods, builtModules := f.builtModules,
    envAuditTimedOut := f.envAuditTimedOut, envAuditErr? := f.envAuditErr?,
    propMetaMap := f.propMetaMap, propElabMap := f.propElabMap
  }
  let lp ← match ← loadPropProofRuns inp pf u with
    | .ok x => pure x
    | .error fs => return CoreOut.ofLegacy fs
  let recDoc ← match ← loadRecordToml inp lp.recRel with
    | .ok d => pure d
    | .error fs => return CoreOut.ofFindings fs

  let mut propEntryNames : Std.HashSet String := {}
  for (_, ent) in f.freshByRef.toList do
    if let some nm := valFieldStr? ent "name" then
      propEntryNames := propEntryNames.insert ("Elements." ++ nm)
  for n in [1:49] do
    propEntryNames := propEntryNames.insert s!"Elements.BookI.Prop{n}"
  let attachedNames : Std.HashSet String := Id.run do
    let mut s : Std.HashSet String := {}
    if let some me := f.freshByRef[u.short]? then
      for ar in (valField? me "attached" >>= valList?).getD #[] |>.filterMap valStr? do
        if let some ae := f.freshByRef[ar]? then
          if let some nm := valFieldStr? ae "name" then
            s := s.insert ("Elements." ++ nm)
    return s

  let passages := (valField? recDoc "passage" >>= valList?).getD #[]
  let mut fs : Array Finding := #[]
  for pVal in passages do
    let atStr := (valFieldStr? pVal "at").getD ""
    let kind := (valFieldStr? pVal "kind").getD ""
    if kind != "carried" then continue
    let helper := (valFieldStr? pVal "helper").getD ""
    let run ← match findRunForAt lp.runs atStr with
      | .ok r => pure r
      | .error err =>
        let k := if containsSub err "ambiguous" then s!"ambiguous_at:{atStr}" else s!"missing_at:{atStr}"
        fs := fs.push { key := k, msg := s!"{lp.recRel}: {err} in {lp.leanRel}" }
        continue
    let leanCode := String.intercalate "\n" run.codeLines.toList
    if (trimStr leanCode).isEmpty && carriedStandalone f.factsOutcome f.freshByRef f.theoremNames f.envNames
        f.entryWalked f.entryBadAxioms u helper lp.extraNs then continue
    if trimStr leanCode |>.isEmpty then
      fs := fs.push { key := s!"carried_empty:{atStr}", msg := s!"{lp.recRel}: carried passage '{clipStr atStr 40}' has no Lean beneath it" }
      continue
    let rConsts := runConstNames lp.elabInfo run
    if !helper.isEmpty then
      if let .timeout step msg := f.factsOutcome then
        fs := fs.push { key := s!"timeout:{step}", msg := msg }
        continue
      let clean := stripPrefixIf helper "Elements."
      let rawCands := #[helper, "Elements." ++ clean] ++ lp.extraNs.map (· ++ "." ++ helper)
      let mut resolved : Array String := #[]
      for c in rawCands do
        if attachedNames.contains c && !resolved.contains c then
          resolved := resolved.push c
      if resolved.isEmpty then
        fs := fs.push { key := s!"carried_helper:{atStr}", msg := s!"{lp.recRel}: carried helper '{helper}' is not an attached entry of {u.short}" }
      else if resolved.size > 1 then
        fs := fs.push { key := s!"carried_helper_ambiguous:{atStr}", msg := s!"{lp.recRel}: carried helper '{helper}' matches multiple attached entries ({String.intercalate ", " resolved.toList})" }
      else
        let exactConst := resolved[0]!
        if !rConsts.contains exactConst then
          fs := fs.push { key := s!"carried_helper_uncalled:{atStr}", msg := s!"{lp.recRel}: carried helper '{exactConst}' is not called beneath '{clipStr atStr 40}'" }
    else
      if !rConsts.any (isConstructionConst f.existsDecls propEntryNames) then
        fs := fs.push { key := s!"carried_noconst:{atStr}", msg := s!"{lp.recRel}: carried passage '{clipStr atStr 40}' calls no construction beneath it" }

  return CoreOut.ofLegacy fs

private def e11Causes : Array String := #[
  "build", "env_audit", "read_lean", "meta", "missing_prop", "elab", "scan",
  "read_rec", "toml", "ambiguous_at", "missing_at", "carried_empty",
  "carried_helper", "carried_helper_ambiguous", "carried_helper_uncalled", "carried_noconst"
]

def control : Control := {
  id := "E11"
  family := "edition"
  scope := "unit"
  control := "Record passages true: a passage marked carried has a construction beneath"
  redWhen := "carried with nothing beneath"
  upstream := "E01 E04"
  release := "all"
  note := "Round 7: carried passage helper or construction call beneath -- run"
  edges := #[{
    id := "record_carried"
    fromPats := #["proof:u"]
    toPat := "record:u"
    check := "record_carried"
    status := .built
    order := 110
    note := "E11: Passages marked carried in review/I/NN.toml call a construction beneath their -- run (or name an attached helper)"
  }]
  routes := #[{
    check := "record_carried"
    clean := "testdata/chain/clean"
    plant := "testdata/chain/bad-record-carried"
    target := "record:I.1"
    key := "carried_noconst:Carry a construction cleanly."
    keyPrefix := "carried_noconst:"
  }]
  inputs := #["Elements/BookI/PropNN.lean", "review/I/NN.toml"]
  causes := e11Causes
  legacyCauses := e11Causes
}

end V1.Controls.E11

/-! ## Adapter -/

namespace V1.Controls.E11

open V1.Chain
open V1.Controls

def facts (ctx : ChainCtx) (_u : BookIUnit) : Facts := {
  timedOutMods := ctx.timedOutMods
  failedBuildMods := ctx.failedBuildMods
  builtModules := ctx.builtModules
  envAuditTimedOut := ctx.envAuditTimedOut
  envAuditErr? := ctx.envAuditErr?
  propMetaMap := ctx.propMetaMap
  propElabMap := ctx.propElabMap
  freshByRef := ctx.freshByRef
  factsOutcome := ctx.factsOutcome
  existsDecls := ctx.existsDecls
  theoremNames := ctx.theoremNames
  envNames := ctx.envNames
  entryWalked := ctx.entryWalked
  entryBadAxioms := ctx.entryBadAxioms
}

def checks : Array (String × EdgeCheckFn) := #[
  ("record_carried", leanUnitAdapter core facts)
]

end V1.Controls.E11

namespace V1.Chain

def checkRecordCarried : EdgeCheckFn :=
  V1.Controls.leanUnitAdapter V1.Controls.E11.core V1.Controls.E11.facts

end V1.Chain
