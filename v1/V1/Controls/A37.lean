import V1.Controls.Core
import V1.Controls.Shared.TreeInputs

namespace V1.Controls.A37
open V1 V1.Chain V1.Controls

/-! ## Core -/

private def liftExcept {α : Type} (r : Except Finding α) : ExceptT Finding IO α :=
  ExceptT.mk (pure r)

private def readInput (inp : CoreIn) (path : String) : ExceptT Finding IO String := do
  let p := inp.tree / path
  if !(← p.pathExists) then throw (inputMissing path s!"missing {path}")
  if !(← isRegularFile p) then throw (inputUnreadable path s!"not a regular file: {path}")
  let txt ← ExceptT.mk (inp.readDeclared path)
  if txt.isEmpty then throw (inputEmpty path s!"zero bytes: {path}")
  return txt

/-- The guard form of Core.lean's `jsonUniqueKeys`, specialized to the top-level inventory.
    Run after strict JSON parsing. Decode string tokens so escaped aliases count as the same name;
    track arrays as well as objects so nested lookalikes cannot become inventory keys. -/
private def duplicateNames (txt : String) : Except Finding (Array String) := do
  let bad := inputMalformed "facts.json" "ambiguous axiom_types or non-string axiom statement"
  let cs := txt.toList.toArray
  let mut depth := 0
  let mut start? : Option Nat := none
  let mut inside := false
  let mut tables := 0
  let mut names : Array String := #[]
  let mut duplicates : Array String := #[]
  let mut i := 0
  while i < cs.size do
    if cs[i]! == '{' || cs[i]! == '[' then
      depth := depth + 1
      if start? == some i then inside := true
    else if cs[i]! == '}' || cs[i]! == ']' then
      if inside && depth == 2 then inside := false
      depth := depth - 1
    else if cs[i]! == '"' then
      let begin := i
      i := i + 1
      let mut escaped := false
      while i < cs.size do
        if !escaped && cs[i]! == '"' then break
        escaped := !escaped && cs[i]! == '\\'
        i := i + 1
      let stop := i + 1
      let mut next := stop
      while next < cs.size && cs[next]!.isWhitespace do next := next + 1
      if next < cs.size && cs[next]! == ':' then
        let token := String.ofList (cs.extract begin stop).toList
        let key ← ((Lean.Json.parse token).bind Lean.Json.getStr?).mapError (fun _ => bad)
        next := next + 1
        while next < cs.size && cs[next]!.isWhitespace do next := next + 1
        if depth == 1 && key == "axiom_types" then
          tables := tables + 1
          if tables > 1 then throw bad
          start? := some next
        if inside && depth == 2 then
          if next >= cs.size || cs[next]! != '"' then throw bad
          if names.contains key && !duplicates.contains key then duplicates := duplicates.push key
          names := names.push key
    i := i + 1
  return duplicates

/-- The key of an axiom name: the name as its one anchor when it is one (no `:`, so it cannot split into several
    anchors; never the control's id, which `keyLintFor` refuses; an anchor form of its own), else its hash anchor.
    S5 review A-37 F2: the context-free `keyLint` of the joined key let `Postulate1:Postulate2` stand as two anchors
    and `A-37` as the control's id. -/
private def named (cause name msg : String) : Finding :=
  let single := !name.contains ':' && name != "A-37" && (anchorForm? name).isSome
  { key := mkKey cause [if single then name else hashAnchor name],
    msg := s!"{name}: {msg}" }

/-- Compare the entire admitted inventory, including axioms no entry uses. Statements remain exact strings.
    Review A-37 hole 1: inside `Shared.withTreeInputs` (I0 step 04e, the rule of A-38 and X03 on this node), so a
    directory alias such as a linked `Certificate/` is `input_unreadable`, never a lock read from outside the tree. -/
def core (inp : CoreIn) : IO CoreOut := Shared.withTreeInputs inp do
  let result : ExceptT Finding IO CoreOut := do
    let lockTxt ← readInput inp "Certificate/axioms.lock"
    let lock ← liftExcept ((parseTomlStr lockTxt).mapError
      (fun _ => inputMalformed "Certificate/axioms.lock" "invalid TOML (including repeated names)"))
    let some axes := valField? lock "axioms" >>= valDict?
      | throw (inputMalformed "Certificate/axioms.lock" "missing [axioms] table")
    if axes.isEmpty then throw (inputEmpty "Certificate/axioms.lock" "no admitted axioms")
    if axes.any (fun (_, v) => (valStr? v).isNone) then
      throw (inputMalformed "Certificate/axioms.lock" "non-string axiom statement")
    let txt ← readInput inp "facts.json"
    let facts ← liftExcept ((Lean.Json.parse txt).mapError
      (fun _ => inputMalformed "facts.json" "invalid JSON"))
    let types ← liftExcept ((facts.getObjVal? "axiom_types" >>= Lean.Json.getObj?).mapError
      (fun _ => inputMalformed "facts.json" "expected top-level axiom_types object"))
    let duplicates ← liftExcept (duplicateNames txt)
    if types.isEmpty then throw (inputEmpty "facts.json" "no axiom_types keys")
    let mut rows : Array (String × String) := #[]
    for (name, value) in types.toArray do
      let statement ← liftExcept (value.getStr?.mapError
        (fun _ => inputMalformed "facts.json" s!"non-string statement for {name}"))
      rows := rows.push (name, statement)
    let mut fs := duplicates.map fun n => named "facts_duplicate" n "repeated axiom_types key"
    for (name, value) in axes do
      match rows.find? (·.1 == name) with
      | none => fs := fs.push (named "facts_omitted" name "admitted axiom absent from axiom_types")
      | some (_, statement) =>
        -- review A-37 hole 2: the JSON reader keeps one of a repeated name's statements (the last), so a duplicated
        -- name is judged by `facts_duplicate` alone; otherwise the key set would follow the rows' order.
        if some statement != valStr? value && !duplicates.contains name then
          fs := fs.push (named "facts_changed" name "statement differs from the lock")
    for (name, _) in rows do
      if !axes.any (·.1 == name) then
        fs := fs.push (named "facts_extra" name "axiom_types name absent from the lock")
    return .ofFindings (fs.qsort (fun a b => a.key < b.key))
  match ← result.run with
  | .error f => return .ofFindings #[f]
  | .ok out => return out

def edge : EdgeDecl := {
  id := "certificate_axioms", fromPats := #["foundations", "facts"], toPat := "certificate",
  check := "certificate_axioms", status := .built, order := 1700
}

def route : RouteDecl := {
  check := "certificate_axioms", clean := "testdata/chain/A-37/clean",
  plant := "testdata/chain/A-37/plant-used-union", target := "certificate", key := "facts_omitted:Postulate2"
}

def plants : Array PlantDecl := #[
  { check := "certificate_axioms", fixture := "testdata/chain/A-37/plant-changed", target := "certificate", key := "facts_changed:Postulate1" },
  { check := "certificate_axioms", fixture := "testdata/chain/A-37/plant-extra", target := "certificate", key := "facts_extra:Postulate9" },
  { check := "certificate_axioms", fixture := "testdata/chain/A-37/plant-duplicate", target := "certificate", key := "facts_duplicate:Postulate1" },
  { check := "certificate_axioms", fixture := "testdata/chain/A-37/plant-no-facts", target := "certificate", key := "input_missing:facts.json" },
  { check := "certificate_axioms", fixture := "testdata/chain/A-37/plant-facts-unreadable", target := "certificate", key := "input_unreadable:facts.json" },
  { check := "certificate_axioms", fixture := "testdata/chain/A-37/plant-facts-empty", target := "certificate", key := "input_empty:facts.json" },
  { check := "certificate_axioms", fixture := "testdata/chain/A-37/plant-facts-malformed", target := "certificate", key := "input_malformed:facts.json" },
  { check := "certificate_axioms", fixture := "testdata/chain/A-37/plant-facts-no-types", target := "certificate", key := "input_malformed:facts.json" },
  { check := "certificate_axioms", fixture := "testdata/chain/A-37/plant-types-empty", target := "certificate", key := "input_empty:facts.json" },
  { check := "certificate_axioms", fixture := "testdata/chain/A-37/plant-lock-missing", target := "certificate", key := "input_missing:Certificate/axioms.lock" },
  { check := "certificate_axioms", fixture := "testdata/chain/A-37/plant-lock-unreadable", target := "certificate", key := "input_unreadable:Certificate/axioms.lock" },
  { check := "certificate_axioms", fixture := "testdata/chain/A-37/plant-lock-malformed", target := "certificate", key := "input_malformed:Certificate/axioms.lock" },
  { check := "certificate_axioms", fixture := "testdata/chain/A-37/plant-lock-empty", target := "certificate", key := "input_empty:Certificate/axioms.lock" }
]

def causes : Array String := #["facts_omitted", "facts_extra", "facts_changed", "facts_duplicate"]
def inputs : Array String := #["Certificate/axioms.lock", "facts.json"]

def control : Control := {
  id := "A-37", family := "edition", scope := "book",
  control := "Certificate's axiom inventory is exactly the lock",
  redWhen := "facts.json axiom_types omits, adds, changes or repeats an axiom of Certificate/axioms.lock",
  upstream := "foundations, facts", release := "all",
  note := "R603.8: facts.json axiom_types only; own control, with public fold-ready parts for CONTRACT 3.4 (X03 option)",
  edges := #[edge], routes := #[route], plants, causes, inputs, compared := #[],
  cores := #[("certificate_axioms", .global core)]
}
end V1.Controls.A37

/-! ## Adapter -/
