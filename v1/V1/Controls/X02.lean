import Lean
import V1.Common
import V1.Prove
import V1.Controls.Core
import V1.Controls.Adapt

/-!
# X02: Book I imports nothing of Books II and III

Tier `lean` (global). Checks Book I sources and complete ReleaseI L9 evidence.
-/

namespace V1.Controls.X02

open V1.Chain
open V1.Controls

/-! ## Core -/

/-- A path anchor: the path itself when it is one (it holds a `/` and no whitespace or `:`), else its `hashAnchor`
    (S5 wave 2, X02 F1/advisory F3: a slashless, empty or colon-bearing path is no anchor). -/
private def pathAnchor (rel : String) : String :=
  if !rel.contains '/' || rel.toList.any (fun c => c.isWhitespace || c == ':') then hashAnchor rel else rel

/-- A FIX5 (legacy) anchor kept as written unless it would break the key: empty, holding a `:` (a key separator) or a
    line break or tab, or equal to the control id are given their `hashAnchor` (S5 wave 2, X02 F1/advisory F3). -/
private def legacyAnchor (value : String) : String :=
  if value.isEmpty || value == "X02" || value.toList.any (fun c => c == ':' || c == '\n' || c == '\r' || c == '\t') then
    hashAnchor value
  else value

/-- Read Lean's module header without resolving or executing its imports: an import is what Lean's header parser
    reads as one (line breaks or comments between `import` and the name included; tabs fail closed as
    `input_malformed`), never a comment or a string below the header, and `Elements.BookIIII` is not
    `Elements.BookII`. The key keeps the FIX5 form `import:<file>:import <module>` for ordinary names; a file or module
    name that cannot be a key segment is given its `hashAnchor` (`pathAnchor`, `legacyAnchor`). -/
def scanImports (rel src : String) : IO (Array Finding) := do
  try
    let ic := Lean.Parser.mkInputContext src rel
    let (header, _, messages) ← Lean.Parser.parseHeader ic
    if messages.hasErrors then
      return #[inputMalformed (pathAnchor rel) s!"{rel}: malformed Lean module header"]
    let mut pending : Array Lean.Syntax := #[header.raw]
    let mut i := 0
    let mut modules : Array String := #[]
    while i < pending.size do
      let stx := pending[i]!
      i := i + 1
      if stx.isIdent then
        let name := stx.getId
        if (Lean.Name.mkStr2 "Elements" "BookII").isPrefixOf name ||
            (Lean.Name.mkStr2 "Elements" "BookIII").isPrefixOf name then
          if !modules.contains name.toString then modules := modules.push name.toString
      pending := pending ++ stx.getArgs
    return (sortStrs modules).map fun name =>
      { key := mkKey "import" [pathAnchor rel, legacyAnchor ("import " ++ name)],
        msg := s!"{rel}: Book I imports later book ({name})" }
  catch _ => return #[inputMalformed (pathAnchor rel) s!"{rel}: cannot parse Lean module header"]

structure Facts where
  buildTimedOut : Bool
  releaseTimedOut : Bool
  releaseReport : ReleaseIReport
  /-- The Book I entries the chain expects ReleaseI to judge (filled by the adapter): each needs an L9 verdict. -/
  bookIEntries : Array String := #[]
  envAuditTimedOut : Bool := false
  envAuditErr? : Option String := none

/-- Check every component below the supplied root before opening a declared input. -/
private def inputPath (inp : CoreIn) (rel : String) (directory : Bool) :
    IO (Except Finding System.FilePath) := do
  try
    let mut p := inp.tree
    let parts := (rel.splitOn "/").toArray
    for i in [:parts.size] do
      p := p / parts[i]!
      let md ← p.symlinkMetadata
      let wantDir := i + 1 < parts.size || directory
      if md.type != (if wantDir then .dir else .file) then
        return .error (inputUnreadable (pathAnchor rel) s!"{rel}: symlink or wrong input type")
    return .ok p
  catch e =>
    if (match e with | .noFileOrDirectory .. => true | _ => false) then
      return .error (inputMissing (pathAnchor rel) s!"missing {rel}")
    return .error (inputUnreadable (pathAnchor rel) s!"cannot inspect {rel}")

private def readInput (inp : CoreIn) (rel : String) : IO (Except Finding String) := do
  let p ← match ← inputPath inp rel false with
    | .error f => return .error f
    | .ok p => pure p
  match ← readUtf8File p with
  | .error _ => return .error (inputUnreadable (pathAnchor rel) s!"cannot read UTF-8 input {rel}")
  | .ok src =>
    if (trimStr src).isEmpty then
      return .error (inputEmpty (pathAnchor rel) s!"empty input {rel}")
    return .ok src

/-- Validate the current unit-list bytes and bind their Book I identities to the supplied units. -/
private def checkUnitsInput (inp : CoreIn) : IO (Except Finding Unit) := do
  let rel := "units/units.json"
  let src ← match ← readInput inp rel with
    | .error err => return .error err
    | .ok src => pure src
  let bad := inputMalformed rel "invalid unit-list structure or Book I identities"
  let doc ← match parseJsonStr src with
    | .error _ => return .error bad
    | .ok doc => pure doc
  let some rows := valField? doc "units" >>= valList? | return .error bad
  let mut expected : Array (Nat × String) := #[]
  for row in rows do
    let some kind := valFieldStr? row "kind" | return .error bad
    let some short := valFieldStr? row "short" | return .error bad
    if kind.isEmpty || short.isEmpty then return .error bad
    if kind == "proposition" && short.startsWith "I." then
      let some n := (String.ofList (short.toList.drop 2)).toNat? | return .error bad
      if n < 1 || n > 48 || expected.any (fun p => p.1 == n) then
        return .error bad
      expected := expected.push (n, short)
  if expected.isEmpty || inp.units.isEmpty then
    return .error (inputEmpty rel "no Book I units to check")
  let actual := inp.units.map fun u => (u.num, u.short)
  if expected.qsort (fun a b => a.1 < b.1) != actual.qsort (fun a b => a.1 < b.1) then
    return .error (inputMalformed rel "unit-list identities disagree with supplied Book I units")
  return .ok ()

/-- The declared Book I directory, including support modules; no skipped subdirectories. -/
private def bookInputs (inp : CoreIn) : IO (Except Finding (Array String)) := do
  let rel := "Elements/BookI"
  let p ← match ← inputPath inp rel true with
    | .error f => return .error f
    | .ok p => pure p
  try
    let entries ← walkTreeEntries p [] [] true
    let mut files : Array String := #[]
    for (name, kind) in entries do
      let file := rel ++ "/" ++ name
      if kind != .file then
        return .error (inputUnreadable (pathAnchor file) s!"{file}: symlink or special input")
      if name.endsWith ".lean" then files := files.push file
    if files.isEmpty then return .error (inputEmpty rel "no Lean sources in Elements/BookI")
    return .ok files
  catch _ => return .error (inputUnreadable rel "cannot enumerate Elements/BookI")

/-- The root Book I module `Elements/BookI.lean` (`Elements.BookI`), optional: absent (or under an `Elements` that is
    not a real folder, which `bookInputs` refuses) it is not read; present it is a regular file, else refused
    (S5 wave 2, X02 advisory F1). -/
private def rootBookInput (inp : CoreIn) : IO (Except Finding (Option String)) := do
  let rel := "Elements/BookI.lean"
  try
    if (← (inp.tree / "Elements").symlinkMetadata).type != .dir then return .ok none
    if (← (inp.tree / rel).symlinkMetadata).type != .file then
      return .error (inputUnreadable (pathAnchor rel) s!"{rel}: symlink or wrong input type")
    return .ok (some rel)
  catch e =>
    if (match e with | .noFileOrDirectory .. => true | _ => false) then return .ok none
    return .error (inputUnreadable (pathAnchor rel) s!"cannot inspect {rel}")

def core (inp : CoreIn) (f : Facts) : IO CoreOut := do
  let mut fs : Array Finding := #[]
  let timedOut := f.buildTimedOut || f.releaseTimedOut || f.releaseReport.timedOut
  let mut timeouts : CoreOut := if f.buildTimedOut then
      CoreOut.ofTimeout "build" "timeout: lake build exceeded time limit"
    else if f.releaseTimedOut || f.releaseReport.timedOut then
      CoreOut.ofTimeout "release_i" "timeout: ReleaseI exceeded time limit"
    else {}
  if !f.buildTimedOut && f.envAuditTimedOut then
    timeouts := timeouts ++ CoreOut.ofTimeout "env_audit"
      (f.envAuditErr?.getD "timeout: chain env probe exceeded time limit")
  else if !f.buildTimedOut then
    if let some err := f.envAuditErr? then
      fs := fs.push { key := "env_audit", msg := err }
  let certificate := "Certificate/ReleaseI.lean"
  if let .error err ← readInput inp certificate then fs := fs.push err
  if let .error err ← checkUnitsInput inp then fs := fs.push err
  for u in inp.units do
    let rel := s!"Elements/BookI/Prop{pad2 u.num}.lean"
    if let .error err ← inputPath inp rel false then fs := fs.push err
  if !timedOut then
    let r := f.releaseReport
    -- Every L9 verdict is accounted for (S5 wave 2, X02 advisory F2): each unit, each entry ReleaseI judged and each
    -- entry the chain expects has one; a false one has its failing L9 row; the L9 summary counts at least the
    -- entries' rows and the modules row, and its RED count is the failing rows'. Less is incomplete evidence.
    let l9Fails := (r.globalFails.filter (·.cond == "L9")).size +
      r.unitFails.toList.foldl (fun acc (_, ufs) => acc + (ufs.filter (·.cond == "L9")).size) 0
    let entries := r.entryCondVerdicts.toList
    let counted := (r.summaries["L9"]?).any (fun s => s.green + s.red >= entries.length + 1 && s.red == l9Fails)
    let entryOk := fun (eRef : String) =>
      match (r.entryCondVerdicts[eRef]?).bind (·["L9"]?) with
      | some true => true
      | some false => (r.unitFails.getD ((eRef.splitOn " ").headD eRef) #[]).any
          (fun uf => uf.cond == "L9" && uf.ref == eRef)
      | none => false
    let covered := inp.units.all (fun u =>
      entryOk u.short &&
        (match (r.unitCondVerdicts[u.short]?).bind (·["L9"]?) with
         | some true => true
         | some false => (r.unitFails.getD u.short #[]).any (·.cond == "L9")
         | none => false))
    let entriesOk := entries.all (fun (eRef, _) => entryOk eRef)
    let expectedOk := f.bookIEntries.all entryOk
    let anyFail := !r.globalFails.isEmpty || r.unitFails.toList.any (fun (_, ufs) => !ufs.isEmpty)
    if !r.protocolErrs.isEmpty || !r.sawL9Modules || !counted || !covered || !entriesOk || !expectedOk ||
        (r.sawFinalGreen == r.sawFinalRed) || (r.exitZero != r.sawFinalGreen) || (r.sawFinalGreen && anyFail) ||
        (r.sawFinalRed && !anyFail) then
      let detail := String.intercalate "; " r.protocolErrs.toList
      fs := fs.push (inputMalformed certificate
        ("incomplete or malformed ReleaseI L9 evidence" ++ (if detail.isEmpty then "" else ": " ++ detail)))
  for gf in f.releaseReport.globalFails do
    if gf.cond == "L9" then
      fs := fs.push { key := mkKey "l9" [legacyAnchor gf.ref], msg := gf.msg }
  for (_, ufs) in f.releaseReport.unitFails.toList.toArray.qsort (fun a b => a.1 < b.1) do
    for uf in ufs do
      if uf.cond == "L9" then
        fs := fs.push { key := mkKey "l9" [legacyAnchor uf.ref], msg := uf.msg }
  match ← bookInputs inp with
  | .error err => fs := fs.push err
  | .ok files =>
    for rel in files do
      match ← readInput inp rel with
      | .error err => fs := fs.push err
      | .ok src =>
        fs := fs ++ (← scanImports rel src)
  match ← rootBookInput inp with
  | .error err => fs := fs.push err
  | .ok none => pure ()
  | .ok (some rel) =>
    match ← readInput inp rel with
    | .error err => fs := fs.push err
    | .ok src => fs := fs ++ (← scanImports rel src)
  return CoreOut.ofFindings fs ++ timeouts

private def x02Causes : Array String := #[
  "l9", "import"
]

def control : Control := {
  id := "X02"
  family := "edition"
  scope := "book"
  control := "Book I imports nothing of Books II and III"
  redWhen := "any such import"
  upstream := "-"
  release := "v1"
  note := "Round 7 addendum: Book I import scan and ReleaseI L9 check"
  edges := #[{
    id := "book_i_imports"
    fromPats := #["foundations"]
    toPat := "book:I"
    check := "book_i_imports"
    status := .built
    order := 270
    note := "X02: Book I modules and constants import or reach nothing from Books II or III (ReleaseI L9)"
  }]
  routes := #[{
    check := "book_i_imports"
    clean := "testdata/chain/clean"
    plant := "testdata/chain/bad-book-i-imports"
    target := "book:I"
    key := "import:Elements/BookI/Prop01.lean:import Elements.BookII.Prop01"
    keyPrefix := "import:"
  }]
  inputs := #["Elements/BookI", "Elements/BookI.lean", "Elements/BookI/PropNN.lean", "Certificate/ReleaseI.lean", "units/units.json"]
  causes := x02Causes.push "env_audit"
  legacyCauses := x02Causes
}

end V1.Controls.X02

/-! ## Adapter -/

namespace V1.Controls.X02

open V1.Chain
open V1.Controls

def facts (ctx : ChainCtx) : Facts := {
  buildTimedOut := ctx.buildTimedOut
  releaseTimedOut := ctx.releaseTimedOut
  releaseReport := ctx.releaseReport
  bookIEntries := ctx.bookIEntries
  envAuditTimedOut := ctx.envAuditTimedOut
  envAuditErr? := ctx.envAuditErr?
}

def checks : Array (String × EdgeCheckFn) := #[
  ("book_i_imports", leanGlobalAdapter core facts)
]

end V1.Controls.X02

namespace V1.Chain

def checkBookIImports : EdgeCheckFn :=
  V1.Controls.leanGlobalAdapter V1.Controls.X02.core V1.Controls.X02.facts

end V1.Chain
