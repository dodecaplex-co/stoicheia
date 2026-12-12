import V1.Chain.Types

namespace V1.Chain

/-- A carried attached porism or companion may be proved as its own theorem.
    Ordinary helpers still have to be called beneath their selected passage.
    I1 re-cut (gofaster5 F1, at E1's landing): parameterised on the six context fields it reads instead of
    `ChainCtx`, as E1 did for its shared helpers, so E11's core calls it with its copied facts. Body unchanged. -/
def carriedStandalone (factsOutcome : StepOutcome) (freshByRef : Std.HashMap String Base.Value)
    (theoremNames envNames entryWalked : Std.HashSet String) (entryBadAxioms : Std.HashMap String (Array String))
    (u : BookIUnit) (helper : String) (namespaces : Array String) : Bool := Id.run do
  if helper.isEmpty then return false
  if factsOutcome != .pass then return false
  let some main := freshByRef[u.short]? | return false
  let refs := (valField? main "attached" >>= valList?).getD #[] |>.filterMap valStr?
  let clean := if helper.startsWith "Elements." then String.ofList (helper.toList.drop 9) else helper
  let cands := #[helper, "Elements." ++ clean] ++ namespaces.map (· ++ "." ++ helper)
  let mut matches_ : Array String := #[]
  for ref in refs do
    let some ent := freshByRef[ref]? | continue
    let some name := valFieldStr? ent "name" | continue
    let full := "Elements." ++ name
    if !cands.contains full then continue
    if !matches_.contains full then matches_ := matches_.push full
  if matches_.size != 1 then return false
  let full := matches_[0]!
  let some ent := refs.findSome? (fun ref => do
    let ent ← freshByRef[ref]?
    if (valFieldStr? ent "name").map ("Elements." ++ ·) == some full then some ent else none)
    | return false
  let kind := (valFieldStr? ent "kind").getD ""
  return (kind == "porism" || kind == "companion") &&
    (valFieldStr? ent "status") == some "proved" && theoremNames.contains full && envNames.contains full &&
    entryWalked.contains u.short && (entryBadAxioms.getD u.short #[]).isEmpty

end V1.Chain
