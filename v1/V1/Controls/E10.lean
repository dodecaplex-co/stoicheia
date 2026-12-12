import V1.Common
import V1.Prove
import V1.Controls.Core
import V1.Controls.Adapt

/-!
# E10: record stamps fresh (statement, Lean, text, page, lemmas)

Tier `lean` (unit). Moved at E1 from FIX6C `V1/Chain/Checks.lean` (`checkRecordStamps` and its
stamp helpers, keeping `V1.Chain.computeExpectedTextHash` for tests). Not verbatim since then: the
`page` stamp binds `reading/I/NN.md` last (W030) and refuses a page input holding a NUL byte; an
`Elements/` lemma file the unit does not own enters the `lemmas` stamp by its text form (Book Zero,
`lemmaFileBytes`); the fresh facts are checked before the lemma walk, a failed, malformed or empty
facts step being an `input_malformed:` or `input_empty:Certificate/Facts.lean` finding; an unsafe key
anchor is hashed (`segSafe`); and `core` keeps every known timeout as a timeout.
-/

namespace V1.Controls.E10

open V1.Chain
open V1.Controls

/-! ## Core -/

-- bz begin
/-- The bytes a lemma file adds to the `lemmas` stamp. A file the unit owns, and any file `notOwnedBy` does not
    cover (a path outside `Elements/`, or one not ending `.lean`), is taken as its bytes, prose included. Every
    other `Elements/**.lean` file enters as the SHA-256 of its text form (`textForm`: comments blanked, trailing
    blanks and empty lines dropped, the source itself where Fidelity's scan fails or is unsure); one that is not
    UTF-8 is an error. -/
def lemmaFileBytes (u : BookIUnit) (rel : String) (raw : ByteArray) : Except String ByteArray := do
  if !notOwnedBy u rel then return raw
  let some src := String.fromUTF8? raw | throw "lemma source is not UTF-8"
  return (Base.Sha256.digest (← textForm src).toUTF8).toUTF8

-- bz end
structure Facts where
  freshByRef : Std.HashMap String Base.Value
  buildTimedOut : Bool
  factsOutcome : StepOutcome
  lemmaClosure : Std.HashMap String (Array String) := {}
  lemmaClosureForeign : Std.HashMap String (Array String) := {}
  envAuditTimedOut : Bool := false
  envAuditErr? : Option String := none
  freshFactsDupRefs : Array String := #[]
  freshFactsBadEntries : Nat := 0

def sha16Prefix (bytes : ByteArray) : String :=
  "sha256:" ++ String.ofList ((Base.Sha256.digest bytes).toList.take 16)

/-- Optional collections may be absent or empty, but malformed present data is never discarded. -/
private def checkedEntries (m : Std.HashMap String Base.Value) (u : BookIUnit) :
    Except String (Array String) := do
  let some me := m[u.short]? | throw s!"facts missing entry {u.short}"
  let mut refs := #[u.short]
  if let some attached := valField? me "attached" then
    let some xs := valList? attached | throw "attached is not an array"
    for x in xs do
      let some r := valStr? x | throw "attached contains a non-string"
      if (trimStr r).isEmpty || refs.contains r then throw "empty or repeated attached reference"
      refs := refs.push r
  let checkSites : Base.Value → Except String Unit := fun v => do
    let some sites := valList? v | throw "lemma sites are not an array"
    for site in sites do
      let some path := valFieldStr? site "file" | throw "lemma site has no string file"
      if (trimStr path).isEmpty then throw "lemma site has an empty file"
    pure ()
  for r in refs do
    let some ent := m[r]? | throw s!"facts missing entry {r}"
    if (valDict? ent).isNone then throw s!"facts entry {r} is not a table"
    let some st := valFieldStr? ent "statement" | throw s!"facts entry {r} missing statement"
    if (trimStr st).isEmpty then throw s!"facts entry {r} has an empty statement"
    if let some steps := valField? ent "shared_steps" then
      checkSites steps
    if let some inherited := valField? ent "inherited" then
      let some pairs := valDict? inherited | throw "inherited is not a table"
      for (_, sites) in pairs do checkSites sites
  return refs

private def ownEntryOrder := ownFactRefs

def computeExpectedFingerprint (freshByRef : Std.HashMap String Base.Value) (u : BookIUnit) : Except String String := do
  if freshByRef.isEmpty then throw "fresh facts unavailable for fingerprint"
  let mut stmts : Array String := #[]
  for r in ← checkedEntries freshByRef u do
    let some ent := freshByRef[r]? | throw s!"facts missing entry {r}"
    let some st := valFieldStr? ent "statement" | throw s!"facts entry {r} missing statement"
    stmts := stmts.push st
  return sha16Prefix (String.intercalate "\n" stmts.toList).toUTF8

def computeExpectedTextHash (recDoc : Base.Value) : Except String String := do
  let some pairs := valDict? recDoc | throw "record TOML is not a table"
  let mut outPairs : Array (Base.Str × Base.Value) := #[]
  for (k, v) in pairs do
    if k == "review" then continue
    if k == "statement" then
      if let .dict sp := v then
        outPairs := outPairs.push (Base.str k, .dict (sp.filter fun p => Base.text p.1 != "fingerprint"))
      else
        outPairs := outPairs.push (Base.str k, v)
    else
      outPairs := outPairs.push (Base.str k, v)
  return sha16Prefix (← cjBytes (.dict outPairs))

def computeExpectedVerdictHash (revVal : Base.Value) : Except String String := do
  let some pairs := valDict? revVal | throw "[review] is not a table"
  let stampKeys := #["commit", "lean", "text", "page", "lemmas", "verdict"]
  let mut outPairs : Array (Base.Str × Base.Value) := #[]
  for (k, v) in pairs do
    if !stampKeys.contains k then
      outPairs := outPairs.push (Base.str k, v)
  return sha16Prefix (← cjBytes (.dict outPairs))

/-- The `review.page` stamp's inputs, the regular files of them that `tree` holds, each taken by the stamp as its
    relative name, NUL, bytes, NUL, in this order: `mishnah/I/NN.md`, `figures/I/NN.svg`, the other
    `figures/I/NN-*.svg` (sorted by name), then `reading/I/NN.md` (W030: a reading page that changes under a record
    makes its page stamp stale). The reading page comes last, after the figures, so no earlier input moves and a tree
    without one keeps the stamp it had. `v1 record` checks these same files against the reads' cut manifest and
    read set. -/
def pageInputRels (tree : System.FilePath) (u : BookIUnit) : IO (Array String) := do
  let nn := pad2 u.num
  let mut rels : Array String := #[]
  let mishRel := s!"mishnah/I/{nn}.md"
  if ← isRegularFile (tree / mishRel) then rels := rels.push mishRel
  let mainSvg := s!"figures/I/{nn}.svg"
  if ← isRegularFile (tree / mainSvg) then rels := rels.push mainSvg
  let figDir := tree / "figures/I"
  if ← isPathDir figDir then
    let mut extras : Array String := #[]
    for fn in ← walkRegularFiles figDir defaultSkipDirs do
      if !fn.contains '/' && fn.startsWith s!"{nn}-" && fn.endsWith ".svg" then
        extras := extras.push s!"figures/I/{fn}"
    for er in sortStrs extras do rels := rels.push er
  let readingRel := s!"reading/I/{nn}.md"
  if ← isRegularFile (tree / readingRel) then rels := rels.push readingRel
  return rels

/-- The `review.page` stamp: `sha16Prefix` of `pageInputRels`' files, each taken as its relative name, NUL, bytes,
    NUL, in its order. `v1 restamp` and `v1 accept` call this function. A page input holding a NUL byte is refused
    (an error; E10 reports it as `page`): the inputs are optional, so a NUL inside one would let a deleted figure or
    reading page, appended behind NUL bytes to the file before it, keep the stamp. Without a NUL no stamp changes. -/
def computeExpectedPageHash (tree : System.FilePath) (u : BookIUnit) : IO String := do
  let rels ← pageInputRels tree u
  let mut buf := ByteArray.empty
  for rel in rels do
    let b ← readTreeBytes tree rel
    if b.data.contains 0 then
      throw (IO.userError s!"{rel}: holds a NUL byte, which the page stamp's NUL framing cannot carry")
    buf := buf ++ rel.toUTF8 ++ ByteArray.mk #[0] ++ b ++ ByteArray.mk #[0]
  return sha16Prefix buf

/-- A key anchor taken from the facts, the lemma closure or a lemma path is its tagged hash when it is empty or holds
    an empty colon segment or one equal to the control id `E10`; an ordinary one is itself, so no FIX5 key moves
    (`lemmas_missing:Elements/Foundations/X.lean` is unchanged). The raw value stays in `msg`. -/
private def segSafe (s : String) : String :=
  if s.isEmpty || (s.splitOn ":").any (fun seg => seg.isEmpty || seg == "E10") then hashAnchor s else s

def oneHopLemmaFiles (f : Facts) (u : BookIUnit) : Except Finding (Array String) := do
  if f.buildTimedOut then
    throw { key := "timeout:build", msg := "timeout: lake build exceeded time limit" }
  if let .timeout step msg := f.factsOutcome then
    throw { key := s!"timeout:{step}", msg := msg }
  if let .fail err := f.factsOutcome then
    throw (inputMalformed "Certificate/Facts.lean" s!"fresh facts failed: {err}")
  if f.freshByRef.isEmpty then
    throw (inputEmpty "Certificate/Facts.lean" "fresh facts contain no entries")
  if !f.freshFactsDupRefs.isEmpty || f.freshFactsBadEntries != 0 then
    throw (inputMalformed "Certificate/Facts.lean" "duplicate or malformed fresh facts")
  -- Every ref present, a table with a statement, its sites well formed (E10-F1..F4) before the walk; the walk is the one
  -- the read sets share (V1/Reads.lean oneHopLemmaPaths), its path keys made safe here as E10's own keys are.
  let _ ← (checkedEntries f.freshByRef u).mapError
    (inputMalformed "Certificate/Facts.lean")
  (oneHopLemmaPaths f.freshByRef u segSafe).mapError fun (key, msg) => { key, msg }

def lemmaFileSet (f : Facts) (u : BookIUnit) : Except Finding (Array String) := do
  let oneHop ← oneHopLemmaFiles f u
  if f.envAuditTimedOut then
    throw { key := "timeout:env_audit", msg := "timeout: chain env probe exceeded time limit" }
  if let some err := f.envAuditErr? then
    throw { key := "env_audit", msg := err }
  let ownLean := s!"Elements/BookI/Prop{pad2 u.num}.lean"
  let mut fileSet : Std.HashSet String := {}
  for p in oneHop do fileSet := fileSet.insert p
  for r in ownEntryOrder f.freshByRef u do
    let some paths := f.lemmaClosure[r]?
      | throw { key := s!"lemmas_closure:{segSafe r}", msg := s!"lemma closure unavailable for {r}" }
    if let some fp := (f.lemmaClosureForeign.getD r #[])[0]? then
      -- `?` is the context's mark for a foreign-file list it could not read (`V1/Chain/Context.lean`), never a file
      let msg := if fp == "?" then s!"{r}: the closure probe's list of files outside the unit's imports is malformed" else s!"{r}: closure file {fp} is outside the unit's imports"
      throw { key := s!"lemmas_foreign:{segSafe r}:{segSafe fp}", msg := msg }
    for p in paths do
      let canon ← match canonTreeRelPath p with
        | .ok canon => pure canon
        | .error err => throw { key := s!"lemmas_path:{segSafe p}", msg := s!"invalid referenced lemma path '{p}': {err}" }
      if canon != ownLean then fileSet := fileSet.insert canon
  return sortStrs fileSet.toArray

/-- The closure files the probe found outside the unit's imports (T34 round 2): `lemmaFileSet` refuses them. -/
def lemmaForeignFiles (f : Facts) (u : BookIUnit) : Array String := Id.run do
  let mut fs : Std.HashSet String := {}
  for r in ownEntryOrder f.freshByRef u do
    for p in f.lemmaClosureForeign.getD r #[] do fs := fs.insert p
  return sortStrs fs.toArray

def computeExpectedLemmasHash (inp : CoreIn) (f : Facts) (u : BookIUnit) : IO (Except Finding String) := do
  let files ← match lemmaFileSet f u with
    | .ok files => pure files
    | .error finding => return .error finding
  let mut buf := ByteArray.empty
  for canon in files do
    let owners := inp.fileToNodes.getD canon #[]
    if owners.isEmpty then
      return .error { key := s!"lemmas_unowned:{segSafe canon}", msg := s!"referenced lemma file '{canon}' has no owning chain node" }
    let p ← match ← verifyPathUnderTree inp.tree canon with
      | .ok fp => pure fp
      | .error err => return .error { key := s!"lemmas_missing:{segSafe canon}", msg := s!"referenced lemma file '{canon}': {err}" }
    let raw ← try IO.FS.readBinFile p catch e =>
      return .error { key := s!"lemmas_missing:{segSafe canon}", msg := s!"referenced lemma file '{canon}': {e}" }
    -- bz begin
    let b ← match lemmaFileBytes u canon raw with
      | .error err => return .error { key := s!"lemmas_missing:{segSafe canon}", msg := s!"referenced lemma file '{canon}': {err}" }
      | .ok b => pure b
    -- bz end
    buf := buf ++ canon.toUTF8 ++ ByteArray.mk #[0] ++ b ++ ByteArray.mk #[0]
  return .ok (sha16Prefix buf)

private def coreBody (inp : CoreIn) (f : Facts) (u : BookIUnit) : IO CoreOut := do
  let nn := pad2 u.num
  let recRel := s!"review/I/{nn}.toml"
  let leanRel := s!"Elements/BookI/Prop{nn}.lean"
  let recPath := inp.tree / recRel
  if !(← isRegularFile recPath) then
    return CoreOut.ofFindings #[{ key := "missing_record", msg := s!"missing {recRel}" }]
  let txt ← match ← readTreeUtf8 inp.tree recRel with
    | .ok s => pure s
    | .error err => return CoreOut.ofFindings #[{ key := "read_record", msg := err }]
  let doc ← match parseTomlStr txt with
    | .ok d => pure d
    | .error err => return CoreOut.ofFindings #[{ key := "toml", msg := s!"{recRel}: {err}" }]
  let mut fs : Array Finding := #[]

  let some stmtVal := valField? doc "statement"
    | fs := fs.push { key := "statement", msg := s!"{recRel}: missing [statement]" }; return CoreOut.ofLegacy fs
  let fpGot := (valFieldStr? stmtVal "fingerprint").getD ""
  if fpGot.isEmpty then
    fs := fs.push { key := "fingerprint", msg := s!"{recRel}: missing statement.fingerprint" }
  else if f.buildTimedOut then
    fs := fs.push { key := "timeout:build", msg := "timeout: lake build exceeded time limit" }
  else if let .timeout step msg := f.factsOutcome then
    fs := fs.push { key := s!"timeout:{step}", msg := msg }
  else match computeExpectedFingerprint f.freshByRef u with
    | .error err => fs := fs.push (inputMalformed "Certificate/Facts.lean" err)
    | .ok fpWant =>
      if fpGot != fpWant then
        fs := fs.push { key := "fingerprint", msg := s!"{recRel}: stale statement.fingerprint ({fpGot} != {fpWant})" }

  let some revVal := valField? doc "review"
    | fs := fs.push { key := "review", msg := s!"{recRel}: missing [review]" }; return CoreOut.ofLegacy fs

  let commitGot := (valFieldStr? revVal "commit").getD ""
  if !isHexCommitHash commitGot then
    fs := fs.push { key := "commit", msg := s!"{recRel}: missing or invalid review.commit '{commitGot}'" }

  let leanGot := (valFieldStr? revVal "lean").getD ""
  if !(← isRegularFile (inp.tree / leanRel)) then
    fs := fs.push { key := "lean", msg := s!"missing {leanRel}" }
  else
    try
      let leanWant := sha16Prefix (← readTreeBytes inp.tree leanRel)
      if leanGot != leanWant then
        fs := fs.push { key := "lean", msg := s!"{recRel}: stale review.lean ({leanGot} != {leanWant})" }
    catch e => fs := fs.push { key := "lean", msg := s!"{recRel}: cannot read {leanRel}: {e}" }

  let textGot := (valFieldStr? revVal "text").getD ""
  match computeExpectedTextHash doc with
  | .error err => fs := fs.push { key := "text", msg := err }
  | .ok textWant =>
    if textGot != textWant then
      fs := fs.push { key := "text", msg := s!"{recRel}: stale review.text ({textGot} != {textWant})" }

  let pageGot := (valFieldStr? revVal "page").getD ""
  try
    let pageWant ← computeExpectedPageHash inp.tree u
    if pageGot != pageWant then
      fs := fs.push { key := "page", msg := s!"{recRel}: stale review.page ({pageGot} != {pageWant})" }
  catch e => fs := fs.push { key := "page", msg := s!"{recRel}: the page inputs cannot be stamped: {e}" }

  let lemmasGot := (valFieldStr? revVal "lemmas").getD ""
  match ← computeExpectedLemmasHash inp f u with
  | .error finding => fs := fs.push finding
  | .ok lemmasWant =>
    if lemmasGot != lemmasWant then
      let files := (lemmaFileSet f u).toOption.getD #[]
      fs := fs.push { key := "lemmas", msg := s!"{recRel}: stale review.lemmas ({lemmasGot} != {lemmasWant}) over {files.size} files: {String.intercalate ", " files.toList}" }

  let verdictGot := (valFieldStr? revVal "verdict").getD ""
  match computeExpectedVerdictHash revVal with
  | .error err => fs := fs.push { key := "verdict", msg := err }
  | .ok verdictWant =>
    if verdictGot != verdictWant then
      fs := fs.push { key := "verdict", msg := s!"{recRel}: stale review.verdict ({verdictGot} != {verdictWant})" }

  return CoreOut.ofLegacy fs

/-- Preserve every known timeout, including on an input-error or missing-table return. -/
def core (inp : CoreIn) (f : Facts) (u : BookIUnit) : IO CoreOut := do
  let mut timed : CoreOut := {}
  if f.buildTimedOut then
    timed := timed ++ CoreOut.ofTimeout "build" "lake build exceeded time limit"
  if let .timeout step msg := f.factsOutcome then
    if !(timed.timeouts.any (·.step == step)) then
      timed := timed ++ CoreOut.ofTimeout step msg
  if f.envAuditTimedOut then
    if !(timed.timeouts.any (·.step == "env_audit")) then
      timed := timed ++ CoreOut.ofTimeout "env_audit" "chain env probe exceeded time limit"
  let out ← coreBody inp f u
  return CoreOut.ofFindings (out.findings.filter (fun e => !e.key.startsWith "timeout:")) ++ timed

private def e10Causes : Array String := #[
  "missing_record", "read_record", "toml", "statement", "fingerprint", "review",
  "commit", "lean", "text", "page", "lemmas", "lemmas_path", "lemmas_unowned", "lemmas_missing", "verdict",
  "env_audit", "lemmas_closure", "lemmas_foreign"
]

def control : Control := {
  id := "E10"
  family := "edition"
  scope := "unit"
  control := "Record stamps fresh (statement, Lean, text, page, lemmas)"
  redWhen := "a stamp differs"
  upstream := "E04 E09"
  release := "all"
  note := "Round 7: statement.fingerprint and review.{commit,lean,text,page,lemmas,verdict}; W030: page binds mishnah/I/NN.md, figures/I/NN.svg, figures/I/NN-*.svg and reading/I/NN.md"
  edges := #[{
    id := "record_stamps"
    -- bz begin
    fromPats := #["proof:u", "commentary:u", "figures:u", "foundations"]
    -- bz end
    toPat := "record:u"
    check := "record_stamps"
    status := .built
    order := 100
    note := "Review record stamps (fingerprint, lean, text, page, lemmas, verdict) match current files; review.commit is checked only for its form, against no commit"
  }]
  routes := #[{
    check := "record_stamps"
    clean := "testdata/chain/clean"
    plant := "testdata/chain/bad-record-stamps"
    target := "record:I.1"
    key := "text"
    keyPrefix := "text"
  }]
  inputs := #["review/I/NN.toml", "Elements/BookI/PropNN.lean", "mishnah/I/NN.md",
    "figures/I/NN.svg", "figures/I/NN-*.svg", "reading/I/NN.md",
    "named lemma source files from fresh facts and lemma closure"]
  plants := #[{
    check := "record_stamps"
    fixture := "testdata/chain/E10/plant-two-hop"
    target := "record:I.1"
    key := "lemmas"
  }]
  causes := e10Causes
  legacyCauses := e10Causes
}

end V1.Controls.E10

/-! ## Adapter -/

namespace V1.Controls.E10

open V1.Chain
open V1.Controls

def facts (ctx : ChainCtx) (_u : BookIUnit) : Facts := {
  freshByRef := ctx.freshByRef
  buildTimedOut := ctx.buildTimedOut
  factsOutcome := ctx.factsOutcome
  lemmaClosure := ctx.lemmaClosure
  lemmaClosureForeign := ctx.lemmaClosureForeign
  envAuditTimedOut := ctx.envAuditTimedOut
  envAuditErr? := ctx.envAuditErr?
  freshFactsDupRefs := ctx.freshFactsDupRefs
  freshFactsBadEntries := ctx.freshFactsBadEntries
}

def checks : Array (String × EdgeCheckFn) := #[
  ("record_stamps", leanUnitAdapter core facts)
]

end V1.Controls.E10

namespace V1.Chain

def computeExpectedTextHash (recDoc : Base.Value) : Except String String :=
  V1.Controls.E10.computeExpectedTextHash recDoc

def checkRecordStamps : EdgeCheckFn :=
  V1.Controls.leanUnitAdapter V1.Controls.E10.core V1.Controls.E10.facts

end V1.Chain
