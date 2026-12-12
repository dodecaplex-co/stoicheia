import V1.Chain.Types
-- renderfix: the key grammar (`validCitationKey`), shared with the renderer's record check
import V1.Chain.CitationGrammar
import Fidelity.Scan

namespace V1.Chain

/-- C1 uses the same normalised text and 12-hex SHA-256 anchor as quotations. -/
def citationSentenceAnchor (text : String) : String :=
  String.ofList ((Base.Sha256.digest (Fidelity.norm text).toUTF8).toList.take 12)

-- renderfix: `validCitationKey` (a key is `extra|missing:<12-hex anchor>:<Name>`) lives in V1/Chain/CitationGrammar.lean,
-- unchanged, so that the renderer (V1/Views/Inputs.lean) admits exactly the keys this file admits.

private def reasonHasRuling (reason : String) : Bool := Id.run do
  let cs := reason.toList.toArray
  for i in [:cs.size] do
    if cs[i]! != 'R' || (i > 0 && (cs[i-1]!.isAlphanum || cs[i-1]! == '_')) then continue
    let mut j := i + 1
    while j < cs.size && cs[j]!.isDigit do j := j + 1
    if j - i - 1 >= 2 && j - i - 1 <= 4 &&
        (j == cs.size || !(cs[j]!.isAlphanum || cs[j]! == '_')) then return true
  return false

structure DepartureResult where
  findings : Array Finding := #[]
  listed : Array String := #[]
  deriving Inhabited

/-- Validate entries before discharging their exact raw E05 findings. Empty lists
    are correct: they discharge the empty set. Invalid entries discharge nothing. -/
def applyCitationDepartures (recDoc : Base.Value) (raw : Array Finding)
    (recRel : String) : DepartureResult := Id.run do
  let some route := valField? recDoc "route" | return { findings := raw }
  let some depVal := valField? route "citation_departures" | return { findings := raw }
  let some entries := valList? depVal
    | return { findings := raw.push { key := "departure_malformed:citation_departures", msg := s!"{recRel}: citation_departures must be an array of tables" } }
  let mut errors : Array Finding := #[]
  let mut seen : Std.HashSet String := {}
  let mut accepted : Std.HashSet String := {}
  for entry in entries do
    let keys? := valField? entry "keys" >>= valList?
    let keyVals := keys?.getD #[]
    let keys := keyVals.filterMap valStr?
    let reason := (valFieldStr? entry "reason").getD ""
    let firstKey? := keys[0]? >>= fun key =>
      if key.isEmpty || key.toList.any Char.isWhitespace || (key.splitOn ":").any String.isEmpty then none else some key
    let anchor := firstKey?.getD (String.ofList ((Base.Sha256.digest reason.toUTF8).toList.take 12))
    let malformed := keys?.isNone || keys.isEmpty || keys.size != keyVals.size ||
      keys.any (!validCitationKey ·) || (trimStr reason).isEmpty || (valDict? entry).isNone ||
      ((valDict? entry).getD #[]).any (fun (name, _) => !#["keys", "reason", "passage"].contains name)
    let mut valid := !malformed
    if malformed then
      errors := errors.push { key := s!"departure_malformed:{anchor}", msg := s!"{recRel}: invalid departure fields, keys or empty reason" }
    if reasonHasRuling reason then
      valid := false
      errors := errors.push { key := s!"departure_reason_ruling:{anchor}", msg := s!"{recRel}: departure reason names a ruling id" }
    if let some passageVal := valField? entry "passage" then
      let passage? := valStr? passageVal
      let matches_ := ((valField? recDoc "passage" >>= valList?).getD #[]).filter fun p =>
        (valFieldStr? p "kind") == some "different" && (valFieldStr? p "at") == passage?
      if passage?.isNone || (trimStr (passage?.getD "")).isEmpty || matches_.size != 1 then
        valid := false
        errors := errors.push { key := s!"departure_passage:{anchor}", msg := s!"{recRel}: departure passage must name one different passage" }
    for key in keys do
      if seen.contains key && validCitationKey key then
        errors := errors.push { key := s!"departure_duplicate:{key}", msg := s!"{recRel}: departure key occurs more than once" }
      seen := seen.insert key
      if validCitationKey key && !raw.any (·.key == key) then
        errors := errors.push { key := s!"departure_stale:{key}", msg := s!"{recRel}: listed key is no longer an E05 finding" }
      if valid then accepted := accepted.insert key
  let listed := raw.filterMap fun f => if accepted.contains f.key then some f.key else none
  return { findings := raw.filter (fun f => !accepted.contains f.key) ++ errors, listed }

/-- IO adapter kept beside the control so E05 needs only one call. -/
def evalCitationDepartures (tree : System.FilePath) (u : BookIUnit)
    (measure : IO (Array Finding)) (emit : Bool := false) : IO (Array Finding) := do
  let raw ← measure
  let recRel := s!"review/I/{pad2 u.num}.toml"
  let txt ← match ← readUtf8File (tree / recRel) with
    | .ok s => pure s
    | .error e => return raw.push { key := "read_rec", msg := e }
  if (trimStr txt).isEmpty then
    return raw.push { key := s!"input_empty:{recRel}", msg := s!"{recRel}: empty review record" }
  let doc ← match parseTomlStr txt with
    | .ok d => pure d
    | .error e => return raw.push { key := "toml", msg := s!"{recRel}: {e}" }
  let result := applyCitationDepartures doc raw recRel
  if emit then
    for key in result.listed do IO.println s!"LISTED proof:{u.short} {key}"
  return result.findings

end V1.Chain
