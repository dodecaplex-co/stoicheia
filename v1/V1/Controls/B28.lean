import V1.Controls.A25

namespace V1.Controls.B28
open V1.Chain A25

structure RunRow where
  unit : String
  publicRun : String
  deriving Inhabited, Repr

structure RunPolicy where
  authority : String
  rosterSize : Nat
  approved : String
  rows : Array RunRow
  privateTokens : Array String
  deriving Inhabited

/-- The approved row digest: UTF-8 unit TAB exact public text LF, sorted by unit.
    Fields cannot contain tabs or newlines, so this encoding is unambiguous. -/
def rowsDigest (rows : Array RunRow) : String :=
  digest (String.join ((rows.qsort (fun a b => a.unit < b.unit)).toList.map
    (fun r => r.unit ++ "\t" ++ r.publicRun ++ "\n")))

private def parsePolicy (txt : String) : Except Finding RunPolicy := do
  let a := "policy/RUN-LINES.toml"
  let v ← parseTomlStrict a txt
  onlyKeys a v #["authority", "roster_size", "approved_sha256", "run", "private_tokens"]
  let authority ← require (valFieldStr? v "authority") (inputMalformed a "authority must be a string")
  let rosterSize ← natField a v "roster_size"
  let approved ← field a v "approved_sha256"
  if !hexDigest approved then throw (inputMalformed a "approved_sha256 is not SHA-256")
  let rows ← (← listField a v "run").mapM fun r => do
    onlyKeys a r #["unit", "public_run"]
    let unit ← field a r "unit"
    let publicRun ← field a r "public_run"
    if unit.contains '\t' || publicRun.contains '\t' then throw (inputMalformed a "tab in approved row")
    return { unit, publicRun : RunRow }
  if rows.isEmpty then throw (inputEmpty a "no approved run rows")
  let privateTokens ← (← listField a v "private_tokens").mapM fun v => do
    let some s := valStr? v | throw (inputMalformed a "private_tokens must contain strings")
    if s.isEmpty then throw (inputMalformed a "empty private token")
    return s
  return { authority, rosterSize, approved, rows, privateTokens }

/-- Ruling ids are tokens, not arbitrary R-containing substrings. -/
private def rulingToken (s : String) : Option String := Id.run do
  let cs := s.toList
  if cs.head? != some 'R' then return none
  let ds := cs.drop 1 |>.takeWhile Char.isDigit
  if ds.length < 2 || ds.length > 4 then return none
  let rest := cs.drop (1 + ds.length)
  if rest.head?.any (fun c => c.isAlphanum || c == '_') then return none
  let base := "R" ++ String.ofList ds
  if rest.head? == some '.' then
    let item := rest.drop 1 |>.takeWhile Char.isDigit
    let afterItem := rest.drop (1 + item.length)
    if !item.isEmpty && !afterItem.head?.any (fun c => c.isAlphanum || c == '_') then
      return some (base ++ "." ++ String.ofList item)
  return some base

/-- Every ruling token that starts at a word boundary: an `R` not preceded by a letter, digit or `_` (S5 wave 2, B-28
    hole 3: a `.` before it, as in `See.R354` or `Clean...R354.1`, is a boundary, not part of a word). -/
private def privateTokensIn (txt : String) (tokens : Array String) : Array String := Id.run do
  let cs := txt.toList.toArray
  let mut out := #[]
  for i in [:cs.size] do
    if cs[i]! != 'R' then continue
    if i > 0 && (cs[i-1]!.isAlphanum || cs[i-1]! == '_') then continue
    if let some token := rulingToken (String.ofList (cs.extract i cs.size).toList) then
      if !out.contains token then out := out.push token
  for t in #["boot/", "docs/provenance/", "/home/", "/Users/", "~/", "C:\\Users\\"] ++ tokens do
    if containsSub txt t && !out.contains t then out := out.push t
  return out

/-- A line count of `run` assignments under a `[review]` header, consulted only for a record that is not valid TOML
    (S5 wave 2, B-28 hole 2): TOML forbids a repeated key, so two `run` lines are the `run_lines` case, and any other
    invalid record is `input_malformed`. A valid record is judged by its parse, never by this count. -/
private def runCount (txt : String) : Nat := Id.run do
  let mut inReview := false
  let mut n := 0
  for line in txt.splitOn "\n" do
    let t := trimStr line
    if t.startsWith "[" then inReview := t == "[review]"
    if inReview && t.contains '=' then
      let key := trimStr (t.splitOn "=" |>.headD "")
      if #["run", "\"run\"", "'run'"].contains key then n := n + 1
  return n

/-- A root's real path (S5 wave 2, B-28 hole 1), as `Core.readOutside` resolves an outside root. -/
private def realRoot (root : System.FilePath) (anchor : String) : InputM System.FilePath := ExceptT.mk do
  try return .ok (← IO.FS.realPath root)
  catch e =>
    match e with
    | .noFileOrDirectory .. => return .error (inputMissing anchor "input root absent")
    | _ => return .error (inputUnreadable anchor "input root unreadable")

private def evaluate (inp : CoreIn) : InputM (Array Finding) := do
  let txt ← ExceptT.mk (readPolicy inp "RUN-LINES.toml")
  let p ← liftE (parsePolicy txt)
  let auth ← ExceptT.mk inp.authority
  let mut fs := #[]
  let ids := p.rows.map (·.unit)
  if (trimStr p.authority).isEmpty || p.rows.size != p.rosterSize || inp.units.size != p.rosterSize ||
      ids.any (fun id => (ids.filter (· == id)).size != 1 || !inp.units.any (·.short == id)) ||
      inp.units.any (fun u => !ids.contains u.short) then
    fs := fs.push (finding "roster_size" [] "approved roster is not exactly the release's Book I units")
  let sha := rowsDigest p.rows
  if sha != p.approved || (auth.grants s!"publish:run-lines:{String.ofList (sha.toList.take 16)}").isEmpty then
    fs := fs.push (finding "unapproved" [] "run texts lack an eligible exact digest approval")
  let some evidence := inp.evidence? | throw (inputMissing "--evidence" "cut packet required")
  -- S5 wave 2, B-28 hole 1: `A25.text` refuses a root that is not itself a directory, while the resolver accepts a
  -- root reached through an alias; read both roots from their real paths (links below a root stay refused).
  let realTree ← realRoot inp.tree "tree/files"
  let realEvidence ← realRoot evidence "--evidence"
  for u in inp.units do
    let rel := s!"review/I/{pad2 u.num}.toml"
    let cutRel := "release/cut/" ++ rel
    let original ← text realTree rel rel
    -- Read the cut already made by B-18; no writes and no v1 cut invocation here.
    let cut : Except Finding String ← liftM ((text realEvidence cutRel ("evidence/" ++ cutRel)).run)
    match cut with
    | .error f => fs := fs.push f; fs := fs.push (finding "no_cut" [u.short] "cut record unavailable")
    | .ok c =>
      if c != original then fs := fs.push (finding "cut_differs" [u.short, rel, "record"] "cut must copy the record byte for byte")
    -- S5 wave 2, B-28 hole 2: a valid record is judged by its TOML parse (a comment, a multiline string, a quoted or
    -- dotted key are TOML, not run lines); TOML forbids a repeated key, so an invalid record with two `run` lines is
    -- `run_lines`, and any other invalid record is `input_malformed`, never skipped.
    let v ← match parseTomlStrict rel original with
      | .ok v => pure v
      | .error f =>
        let count := runCount original
        if count < 2 then throw f
        fs := fs.push (finding "run_lines" [u.short] s!"expected one [review].run assignment; got {count}")
        continue
    let some review := valField? v "review" >>= fun r => (valDict? r).map (fun _ => r)
      | fs := fs.push (finding "run_lines" [u.short] "expected one [review].run assignment; got 0"); continue
    if (valField? review "run").isNone then
      fs := fs.push (finding "run_lines" [u.short] "expected one [review].run assignment; got 0")
      continue
    let run ← liftE (field rel review "run")
    if let some row := p.rows.find? (·.unit == u.short) then
      if run != row.publicRun then fs := fs.push (finding "run_form" [u.short] "run differs from approved public text")
      for token in privateTokensIn (run ++ "\n" ++ row.publicRun) p.privateTokens do
        fs := fs.push (finding "run_private" [u.short, identity token] s!"private token in run text: {token}")
  return fs

def core (inp : CoreIn) : IO CoreOut := do
  match ← (evaluate inp).run with
  | .ok fs => return .ofFindings fs
  | .error f => return .ofFindings #[f]

private def plant (dir key : String) : PlantDecl :=
  { check := "cut_run_lines", fixture := "testdata/chain/B-28/" ++ dir, target := "cut:I", key }

def control : Control := {
  id := "B-28"
  family := "records"
  scope := "release"
  control := "Approved public run lines, copied unchanged into the cut"
  redWhen := "run text or cut bytes differ, or exact public text is unapproved"
  upstream := "book, records, cut, policy, evaluation"
  release := "v1"
  edges := #[{
    id := "cut_run_lines", fromPats := #["book:I", "record:u", "policy", "evaluation"]
    toPat := "cut:I", check := "cut_run_lines", status := .built, order := 1310 }]
  routes := #[{
    check := "cut_run_lines", clean := "testdata/chain/B-28/clean"
    plant := "testdata/chain/B-28/plant-old-run", target := "cut:I", key := "run_form:I.1" }]
  plants := #[
    plant "plant-cut-rewrite" "cut_differs:I.1:review/I/01.toml:record", plant "plant-unapproved" "unapproved",
    plant "plant-authority-schema" "input_malformed:policy/AUTHORITY.toml",
    plant "plant-at-missing" "input_missing:--at", plant "plant-future" "unapproved",
    plant "plant-fraction" "unapproved", plant "plant-retired" "unapproved",
    plant "plant-policy-missing" "input_missing:policy/RUN-LINES.toml",
    plant "plant-policy-empty" "input_empty:policy/RUN-LINES.toml",
    plant "plant-policy-malformed" "input_malformed:policy/RUN-LINES.toml",
    plant "plant-policy-unreadable" "input_unreadable:policy/RUN-LINES.toml",
    plant "plant-cut-missing" "input_missing:evidence/release/cut/review/I/01.toml",
    plant "plant-run-lines" "run_lines:I.1", plant "plant-roster" "roster_size",
    plant "plant-reordered" "run_form:I.1"
    , plant "plant-private-punctuation" "run_private:I.1:R354"
  ]
  inputs := #["review/I/NN.toml", "units/units.json", "--evidence:release/cut/review/I/NN.toml",
    "--policy:RUN-LINES.toml", "--policy:AUTHORITY.toml", "--at"]
  causes := #["roster_size", "unapproved", "run_form", "run_private", "run_lines", "cut_differs", "no_cut"]
  compared := #[{ check := "cut_run_lines", input := "review/I/NN.toml" }]
  cores := #[("cut_run_lines", .global core)]
}
end V1.Controls.B28

/-! ## Adapter -/
-- Tier file: All.allChecks builds fileCoreAdapter from control.cores.
