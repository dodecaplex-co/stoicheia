import V1.Controls.Core
import V1.Controls.Adapt

namespace V1.Controls.A25
open V1.Chain

-- Shared by this batch; integration candidates are recorded in NOTES.md.
abbrev InputM := ExceptT Finding IO

def liftE (e : Except Finding α) : InputM α := ExceptT.mk (pure e)

def require (x : Option α) (f : Finding) : Except Finding α :=
  match x with | some a => .ok a | none => .error f

def failInput (f : Finding) : InputM α := throw f

def safeRel (s : String) : Bool :=
  !s.isEmpty && !(System.FilePath.mk s).isAbsolute && !s.contains '\\' && !s.contains '\x00' &&
  !s.toList.any Char.isWhitespace && !s.contains ':' &&
  (s.splitOn "/").all (fun p => !p.isEmpty && p != "." && p != "..")

/-- Tree-relative paths an exception binding may never touch (fixture inputs, embedded Heath scans, checker/work dirs). -/
private def forbiddenBoundPath (s : String) : Bool :=
  let parts := s.splitOn "/"
  let top := parts.headD ""
  parts.contains ".v1-inputs" ||
    parts.any (fun p => V1.defaultSkipDirs.contains p) ||
    #["heath-pages", "heath-1908-pages", "v1"].contains top

def hexDigest (s : String) : Bool :=
  s.length == 64 && s.toList.all (fun c => c.isDigit || ('a' ≤ c && c ≤ 'f'))

def digest (s : String) : String := Base.Sha256.digest s.toUTF8

/-- Hash an identity itself when it cannot be a literal v2 anchor. Never hash a finding key. -/
def identity (s : String) : String :=
  if (#[some "path", some "name", some "word"].contains (anchorForm? s)) && !s.contains ':' && !isUnitId s &&
      !#["A-25", "B-28", "B-88", "B-89"].contains s then s else hashAnchor s

/-- A canonical relative path's bytes, fail closed. The root may be reached through an alias (a linked tree, `/tmp`, a
    linked `--evidence`), as `Core.readOutside` and the resolver accept it: the walk starts from its real path. Below
    the root no link is followed: a link, folder or special file (a FIFO) in the path is `input_unreadable`. -/
def bytes (root : System.FilePath) (rel anchor : String) : InputM ByteArray := ExceptT.mk do
  let anchor := identity anchor
  if !safeRel rel then return .error (inputMalformed anchor "noncanonical relative input path")
  let parts := (rel.splitOn "/").toArray
  try
    let root ← IO.FS.realPath root
    let mut p := root
    let rm ← root.symlinkMetadata
    if rm.type != .dir then return .error (inputUnreadable anchor "input root is not a regular directory")
    for i in [:parts.size] do
      p := p / parts[i]!
      let md ← p.symlinkMetadata
      if (i + 1 == parts.size && md.type != .file) ||
          (i + 1 < parts.size && md.type != .dir) then
        return .error (inputUnreadable anchor "symlink, directory or special file in input path")
    let b ← IO.FS.readBinFile p
    if b.isEmpty then return .error (inputEmpty anchor "zero-byte input")
    return .ok b
  catch e =>
    match e with
    | .noFileOrDirectory .. => return .error (inputMissing anchor "input path absent")
    | _ => return .error (inputUnreadable anchor "input cannot be read")

def text (root : System.FilePath) (rel anchor : String) : InputM String := do
  let b ← bytes root rel anchor
  let some s := String.fromUTF8? b | throw (inputUnreadable (identity anchor) "input is not UTF-8")
  return s

def outside (root : Option System.FilePath) (flag labelPrefix rel : String) : IO (Except Finding String) :=
  (do
    let some p := root | throw (inputMissing flag s!"required {flag} DIR")
    text p rel (labelPrefix ++ "/" ++ rel) : InputM String).run

def table (anchor : String) (v : Base.Value) : Except Finding (Array (String × Base.Value)) :=
  require (valDict? v) (inputMalformed anchor "expected a table")

def onlyKeys (anchor : String) (v : Base.Value) (ks : Array String) : Except Finding Unit := do
  for (k, _) in ← table anchor v do
    if !ks.contains k then throw (inputMalformed anchor s!"unknown field {k}")

def field (a : String) (v : Base.Value) (k : String) : Except Finding String := do
  let some s := valFieldStr? v k | throw (inputMalformed a s!"missing string {k}")
  if (trimStr s).isEmpty || s.contains '\n' || s.contains '\r' then
    throw (inputMalformed a s!"empty or multiline {k}")
  return s

def listField (a : String) (v : Base.Value) (k : String) : Except Finding (Array Base.Value) :=
  require (valField? v k >>= valList?) (inputMalformed a s!"missing array {k}")

def natField (a : String) (v : Base.Value) (k : String) : Except Finding Nat := do
  match valField? v k with
  | some (.int n) => if n > 0 then return n.toNat else throw (inputMalformed a s!"{k} must be positive")
  | _ => throw (inputMalformed a s!"missing positive integer {k}")

def finding (cause : String) (as_ : List String) (msg : String) : Finding :=
  { key := mkKey cause as_, msg }

inductive ExceptionAnchor where
  | sentence (n : Nat) (sha256 : String)
  | row (key : String)
  | decl (name : String)
  deriving Repr, BEq, Inhabited

structure ExceptionRow where
  id : String
  ruling : String
  kind : String
  check : String
  unit : String
  anchor : ExceptionAnchor
  excuses : Array String
  bound : Array (String × String)
  active : Bool
  deriving Repr, Inhabited

private def parseAnchor (v : Base.Value) : Except Finding ExceptionAnchor := do
  let a := "policy/EXCEPTIONS.toml"
  let t ← table a v
  if t.size == 2 && (valField? v "sentence").isSome then
    onlyKeys a v #["sentence", "text_sha256"]
    let n ← natField a v "sentence"
    let sha ← field a v "text_sha256"
    if !hexDigest sha then throw (inputMalformed a "invalid sentence digest")
    return .sentence n sha
  if t.size == 1 then
    if (valField? v "row").isSome then return .row (← field a v "row")
    if (valField? v "decl").isSome then return .decl (← field a v "decl")
  throw (inputMalformed a "anchor must be exactly sentence+digest, row, or decl")

private def parseExceptions (txt : String) : Except Finding (Array ExceptionRow) := do
  let a := "policy/EXCEPTIONS.toml"
  let v ← parseTomlStrict a txt
  onlyKeys a v #["schema", "exception"]
  if (← field a v "schema") != "stoicheia.exceptions/1" then
    throw (inputMalformed a "wrong exception schema")
  let rs ← listField a v "exception"
  if rs.isEmpty then throw (inputEmpty a "exception register has no rows")
  rs.mapM fun r => do
    onlyKeys a r #["id", "ruling", "kind", "check", "unit", "anchor", "excuses", "bound", "status", "note"]
    let id ← field a r "id"
    let ruling ← field a r "ruling"
    let kind ← field a r "kind"
    if !#["citation", "map", "construction", "unknown_row", "distance"].contains kind then
      throw (inputMalformed a "unknown exception kind")
    let check ← field a r "check"
    let unit ← field a r "unit"
    let some av := valField? r "anchor" | throw (inputMalformed a "missing anchor")
    let anchor ← parseAnchor av
    let excuses ← (← listField a r "excuses").mapM fun x =>
      require (valStr? x) (inputMalformed a "non-string excuse")
    let some bv := valField? r "bound" | throw (inputMalformed a "missing bound table")
    let bound ← (← table a bv).mapM fun (p, x) => do
      let some sha := valStr? x | throw (inputMalformed a "non-string bound digest")
      if !safeRel p || forbiddenBoundPath p || !hexDigest sha then throw (inputMalformed a "invalid bound path/digest")
      return (p, sha)
    if bound.isEmpty then throw (inputEmpty a "exception binds no files")
    let st ← field a r "status"
    if st != "active" && st != "retired" then throw (inputMalformed a "invalid status")
    return { id, ruling, kind, check, unit, anchor, excuses, bound, active := st == "active" }

def loadExceptions (inp : CoreIn) : IO (Except Finding (Array ExceptionRow)) := do
  return (← readPolicy inp "EXCEPTIONS.toml").bind parseExceptions

private def skipSpaces (cs : Array Char) (idx : Nat) : Nat := Id.run do
  let mut k := idx
  while k < cs.size && cs[k]! == ' ' do k := k + 1
  return k

private def isEuclidAbbrevBeforeDot (cs : Array Char) (dotIdx : Nat) : Bool := Id.run do
  if dotIdx == 0 then return false
  let mut i := dotIdx
  while i > 0 && cs[i - 1]!.isAlpha do i := i - 1
  let word := String.ofList (cs.extract i dotIdx).toList
  if word.isEmpty then return false
  if ["Post", "Def", "Prop", "Cor", "Por", "vol", "p", "pp", "cf"].contains word then
    return true
  if word == "Q" then
    return true
  if word == "E" then
    let before := trimStr (String.ofList (cs.extract 0 i).toList)
    if before.endsWith "Q." then return true
  if word == "C" then
    let k := skipSpaces cs (dotIdx + 1)
    if k + 1 < cs.size && cs[k]! == 'N' && cs[k + 1]! == '.' then return true
  return false

private def attachTrailingHeathBrackets (cs : Array Char) (startAfterPunct : Nat) : Nat := Id.run do
  let mut endIdx := startAfterPunct
  let mut scan := endIdx
  while scan < cs.size do
    let wsEnd := skipSpaces cs scan
    if wsEnd < cs.size && cs[wsEnd]! == '[' then
      let mut closeB := wsEnd + 1
      while closeB < cs.size && cs[closeB]! != ']' do closeB := closeB + 1
      if closeB < cs.size then
        endIdx := closeB + 1
        scan := endIdx
        continue
    break
  return endIdx

private def startsWithAt (cs : Array Char) (idx : Nat) (pat : String) : Bool := Id.run do
  let ps := pat.toList.toArray
  if idx + ps.size > cs.size then return false
  for k in [:ps.size] do
    if cs[idx + k]! != ps[k]! then return false
  return true

/-- Split the fidelity proof comment stream into Euclid sentences with E05's exact boundary rules
    (`extractProofSentences`: trailing Heath brackets, `; I say ` / `; [I say ` / `; Cap`, and abbreviations). -/
private def sentences (stream : String) : Array String := Id.run do
  let cs := (Fidelity.norm stream).toList.toArray
  if cs.isEmpty then return #[]
  let mut out : Array String := #[]
  let mut segStart : Nat := 0
  let mut bDepth : Nat := 0
  let mut pDepth : Nat := 0
  let mut inQ := false
  let mut i : Nat := 0
  while i < cs.size do
    let c := cs[i]!
    if c == '"' then
      inQ := !inQ
    else if !inQ then
      if c == '[' then bDepth := bDepth + 1
      else if c == ']' && bDepth > 0 then bDepth := bDepth - 1
      else if c == '(' then pDepth := pDepth + 1
      else if c == ')' && pDepth > 0 then pDepth := pDepth - 1
      else if bDepth == 0 && pDepth == 0 && (c == '.' || c == '?' || c == '!' || c == ';') then
        let atEndOrSpace := i + 1 >= cs.size || cs[i + 1]! == ' '
        let doSplit : Option Nat :=
          if c == ';' then
            if atEndOrSpace then
              let endIdx := attachTrailingHeathBrackets cs (i + 1)
              let peek := skipSpaces cs endIdx
              let nextCapWord := peek + 1 < cs.size && cs[peek]!.isUpper && cs[peek + 1]!.isLower
              if startsWithAt cs peek "I say " || startsWithAt cs peek "[I say " || nextCapWord then
                some endIdx
              else none
            else none
          else
            if atEndOrSpace && (c != '.' || !isEuclidAbbrevBeforeDot cs i) then
              some (attachTrailingHeathBrackets cs (i + 1))
            else none
        if let some endIdx := doSplit then
          let raw := Fidelity.norm (String.ofList (cs.extract segStart endIdx).toList)
          if !raw.isEmpty then out := out.push raw
          i := skipSpaces cs endIdx
          segStart := i
          continue
    i := i + 1
  if segStart < cs.size then
    let raw := Fidelity.norm (String.ofList (cs.extract segStart cs.size).toList)
    if !raw.isEmpty then out := out.push raw
  return out

private def checkNames : InputM (Array String) := do
  let some root ← checkerInstallRoot? | throw (inputMissing "checker/chain/LINKS.toml" "checker installation unavailable")
  let txt ← text root "chain/LINKS.toml" "checker/chain/LINKS.toml"
  let doc ← liftE (parseTomlStrict "checker/chain/LINKS.toml" txt)
  let edges ← liftE (listField "checker/chain/LINKS.toml" doc "edge")
  let mut names := #[]
  for e in edges do
    names := names.push (← liftE (field "checker/chain/LINKS.toml" e "check"))
  -- Controls metadata is also inspected: a retired check cannot be hidden there.
  let ct ← text root "chain/CONTROLS.toml" "checker/chain/CONTROLS.toml"
  let cv ← liftE (parseTomlStrict "checker/chain/CONTROLS.toml" ct)
  let controls ← liftE (listField "checker/chain/CONTROLS.toml" cv "control")
  for c in controls do
    if let some n := valFieldStr? c "check" then names := names.push n
    if let some rs := valField? c "route" >>= valList? then
      for r in rs do
        if let some n := valFieldStr? r "check" then names := names.push n
  if names.isEmpty then throw (inputEmpty "checker/chain/LINKS.toml" "no checks")
  return names

/-- The substantive missing/extra vocabulary E05 emits, without accepting arbitrary Lean identifiers. -/
private def citationName (name : String) (onlyPropPost : Bool) : Bool :=
  let numbered := fun stem => name.startsWith stem &&
    let tail := String.ofList (name.toList.drop stem.length)
    !tail.isEmpty && tail.toList.all Char.isDigit && tail.toNat?.any (· > 0)
  numbered "Prop" || numbered "Postulate" || (!onlyPropPost &&
    (numbered "CommonNotion" || numbered "Definition" || #["IsRightAngle", "Parallel"].contains name))

private def stripAxiomPrefix (s : String) : String :=
  let s := if s.startsWith "Elements." then String.ofList (s.toList.drop 9) else s
  if s.startsWith "Tacit." then String.ofList (s.toList.drop 6) else s

private def loadAxiomNames (inp : CoreIn) : InputM (Array String) := do
  let a := "Certificate/axioms.lock"
  let lock ← text inp.tree a a
  let lv ← liftE (parseTomlStrict a lock)
  let some av := valField? lv "axioms" | throw (inputMalformed a "missing axioms")
  let axs ← liftE (table a av)
  if axs.isEmpty then throw (inputEmpty a "axiom roster has no entries")
  if axs.any (fun (ax, value) => (trimStr ax).isEmpty || (valStr? value).all (fun s => (trimStr s).isEmpty)) then
    throw (inputMalformed a "axiom types must be nonempty strings")
  return axs.map (·.1)

private def rowFindings (inp : CoreIn) (auth : AuthorityTable) (axioms : Array String) (r : ExceptionRow) :
    InputM (Array Finding) := do
  let mut fs := #[]
  let rid := identity r.id
  let add := fun c as_ m => finding c (rid :: as_) m
  let grant := "exception:" ++ r.id
  if !(auth.grants grant).contains r.ruling then
    fs := fs.push (add "unapproved" [] "row has no eligible approval from its named ruling")
  if r.active then
    if let some now := auth.evalAt? then
      if auth.rows.any (fun ar => ar.status == "in-force" && ar.atInstant.le now &&
          (ar.retires.contains grant || ar.retires.contains r.ruling)) then
        fs := fs.push (add "retired" [] "active exception has an eligible retirement")
  for (path, sha) in r.bound do
    let got : Except Finding ByteArray ← liftM ((bytes inp.tree path path).run)
    match got with
    | .error f => fs := fs.push f; fs := fs.push (add "stale_bytes" [identity path] "bound input unavailable")
    | .ok b =>
      if Base.Sha256.digest b != sha then
        fs := fs.push (add "stale_bytes" [identity path] "bound bytes changed")
    let bind := s!"bind:{r.id}:{path}:{String.ofList (sha.toList.take 16)}"
    if (auth.grants bind).isEmpty then
      fs := fs.push (add "rebind_unauthorized" [identity path] "no eligible grant for this exact row, path and digest")
  let nn := r.unit.splitOn "." |>.getLast!
  let some n := nn.toNat? | return fs.push (add "scope" [] "invalid unit anchor")
  let hp := s!"heath/I/{pad2 n}.md"
  let lp := s!"Elements/BookI/Prop{pad2 n}.lean"
  if let .sentence _ _ := r.anchor then
    if !r.bound.any (·.1 == hp) || !r.bound.any (·.1 == lp) then
      fs := fs.push (add "scope" [] "a sentence exception must retain both its Heath and Lean byte bindings")
  let hr : Except Finding String ← liftM ((text inp.tree hp hp).run)
  let ht ← match hr with
    | .ok t => pure t
    | .error f => return if fs.any (·.key == f.key) then fs else fs.push f
  let lr : Except Finding String ← liftM ((text inp.tree lp lp).run)
  let lt ← match lr with
    | .ok t => pure t
    | .error f => return if fs.any (·.key == f.key) then fs else fs.push f
  let (_, proof) ← liftE ((parseHeathText ht).mapError (inputMalformed hp))
  let sc ← liftE ((Fidelity.scan lt).mapError (inputMalformed lp))
  let some th := Fidelity.mainTheorem lt sc n | throw (inputMalformed lp "main theorem unavailable")
  let leanS := sentences (Fidelity.proofWords lt th)
  let heathS := sentences proof
  let scopeOk := match r.anchor with
    | .sentence k sha => k > 0 && (leanS[k-1]?).any (digest · == sha) &&
        (heathS[k-1]?).any (digest · == sha)
    -- The frozen input has no environment or authoritative map-row resolver.
    -- Refuse these rows instead of excusing on a textual resemblance.
    | .row _ | .decl _ => false
  let excusesOk := !r.excuses.isEmpty && r.excuses.all (fun s =>
    let ps := s.splitOn ":"
    ps.length == 2 && #["missing", "extra"].contains (ps.headD "") &&
      citationName (ps[1]!) (ps.headD "" == "extra"))
  if !scopeOk || !excusesOk || r.check != "proof_citations" then
    fs := fs.push (add "scope" [] "anchor or exact excused cause cannot be resolved")
  if r.kind == "construction" then
    for excuse in r.excuses do
      let name := excuse.splitOn ":" |>.getLast!
      let stripped := stripAxiomPrefix name
      if !name.isEmpty && axioms.any (fun ax => ax == name || (!stripped.isEmpty && stripAxiomPrefix ax == stripped)) then
        fs := fs.push (add "scope_axiom" [identity name] "construction exception cannot excuse a placing axiom")
  if r.kind == "unknown_row" then
    match r.anchor with
    | .row key =>
      if (auth.grants s!"unknown:{r.id}:{key}").isEmpty then
        fs := fs.push (add "unknown_row" [] "unknown row is not named by an eligible grant")
    | _ => fs := fs.push (add "scope" [] "unknown-row exception requires a row anchor")
  return fs

private def validateRows (inp : CoreIn) (u : BookIUnit) (rows : Array ExceptionRow)
    (auth : AuthorityTable) (names axioms : Array String) : InputM (Array Finding) := do
  let mut fs := #[]
  let mut seen := #[]
  if names.contains "distance_score" || rows.any (·.kind == "distance") then
    fs := fs.push (finding "retired_rule" ["distance"] "distance-score rule is retired")
  for r in rows do
    let rid := identity r.id
    if seen.contains r.id then fs := fs.push (finding "duplicate" [rid] "duplicate exception id")
    seen := seen.push r.id
    if !inp.units.any (·.short == r.unit) then
      fs := fs.push (finding "unknown_unit" [rid] "exception names an unknown unit")
    if !names.contains r.check then fs := fs.push (finding "unknown_check" [rid] "exception names an unknown check")
    if r.unit == u.short && r.active then fs := fs ++ (← rowFindings inp auth axioms r)
  return fs

private def evaluate (inp : CoreIn) (u : BookIUnit) : InputM (Array Finding) := do
  let rows ← ExceptT.mk (loadExceptions inp)
  let auth ← ExceptT.mk inp.authority
  let names ← checkNames
  let axioms ← loadAxiomNames inp
  validateRows inp u rows auth names axioms

def core (inp : CoreIn) (u : BookIUnit) : IO CoreOut := do
  match ← (evaluate inp u).run with
  | .ok fs => return .ofFindings fs
  | .error f => return .ofFindings #[f]

/-- The register's excusing lookup, for a check that excuses through the register. Revalidates the whole register and
    this row on every call; duplicate/unknown/retired-rule register faults also prevent an excuse. Not yet the only
    one: E05 (`proof_citations`) still excuses its four I.36/I.48 sentences from its own `e05Exceptions`
    (`V1/Controls/E05.lean`) and does not call this (S5 wave 2, open: the fix is E05's and its edge's). -/
def liveException? (inp : CoreIn) (check unit : String) (anchor : ExceptionAnchor) (cause : String) :
    IO (Option ExceptionRow) := do
  let some u := inp.units.find? (·.short == unit) | return none
  let res ← (do
    let rows ← ExceptT.mk (loadExceptions inp)
    let auth ← ExceptT.mk inp.authority
    let names ← checkNames
    let axioms ← loadAxiomNames inp
    let fs ← validateRows inp u rows auth names axioms
    if !fs.isEmpty then return none
    return rows.find? (fun r => r.active && r.check == check && r.unit == unit && r.anchor == anchor && r.excuses.contains cause)
    : InputM (Option ExceptionRow)).run
  return res.toOption.getD none

private def plant (dir key : String) : PlantDecl :=
  { check := "exceptions_bound", fixture := "testdata/chain/A-25/" ++ dir, target := "clear:I.1", key }

def control : Control := {
  id := "A-25"
  family := "records"
  scope := "unit"
  control := "One authority-bound, scoped and live exception register"
  redWhen := "an exception lacks exact approval, scope, current bytes or lifecycle authority"
  upstream := "text, proof, record, foundations, policy, checker, evaluation"
  release := "v1"
  -- RELGATE U8: C-09 and B-35 are merged into A-25's own registry row (merged_from), no registry rows of their own,
  -- so not folds: X10 refuses a claimed fold that is no registry row (fold_unbound).
  edges := #[{
    id := "exceptions_bound"
    fromPats := #["text:u", "proof:u", "record:u", "foundations", "index", "policy", "checker", "evaluation"]
    toPat := "clear:u", check := "exceptions_bound", status := .built, order := 1300 }]
  routes := #[{
    check := "exceptions_bound", clean := "testdata/chain/A-25/clean"
    plant := "testdata/chain/A-25/plant-unapproved", target := "clear:I.1", key := "unapproved:R232.2" }]
  plants := #[
    plant "plant-rebind" "rebind_unauthorized:T.1:Elements/BookI/Prop01.lean",
    plant "plant-stale" "stale_bytes:T.1:Elements/BookI/Prop01.lean",
    plant "plant-retired" "retired:T.1", plant "plant-axiom" "scope_axiom:T.1:Postulate2",
    plant "plant-authority-schema" "input_malformed:policy/AUTHORITY.toml",
    plant "plant-at-missing" "input_missing:--at",
    plant "plant-future" "unapproved:T.1", plant "plant-fraction" "unapproved:T.1",
    plant "plant-two-path" "rebind_unauthorized:T.1:heath/I/01.md",
    plant "plant-before-word" "rebind_unauthorized:T.1:heath/I/01.md",
    plant "plant-register-missing" "input_missing:policy/EXCEPTIONS.toml",
    plant "plant-register-empty" "input_empty:policy/EXCEPTIONS.toml",
    plant "plant-register-malformed" "input_malformed:policy/EXCEPTIONS.toml",
    plant "plant-register-unreadable" "input_unreadable:policy/EXCEPTIONS.toml",
    plant "plant-scope" "scope:T.1", plant "plant-duplicate" "duplicate:T.1",
    plant "plant-bound-drop" "scope:T.1",
    plant "plant-bad-excuse" "scope:T.1",
    plant "plant-lock-empty" "input_empty:Certificate/axioms.lock",
    plant "plant-reordered" "unapproved:R232.2"
  ]
  inputs := #["heath/I/NN.md", "Elements/BookI/PropNN.lean", "Certificate/axioms.lock",
    "units/units.json", "--policy:EXCEPTIONS.toml", "--policy:AUTHORITY.toml", "--at", "checker/chain/LINKS.toml", "checker/chain/CONTROLS.toml", "exception.bound paths"]
  causes := #["duplicate", "unknown_unit", "unknown_check", "retired_rule", "unapproved", "retired", "stale_bytes", "rebind_unauthorized", "scope", "scope_axiom", "unknown_row"]
  compared := #[{ check := "exceptions_bound", input := "Elements/BookI/PropNN.lean" },
    { check := "exceptions_bound", input := "heath/I/NN.md" }]
  cores := #[("exceptions_bound", .unit core)]
}
end V1.Controls.A25

/-! ## Adapter -/
-- Tier file: All.allChecks builds fileCoreAdapter from control.cores.
