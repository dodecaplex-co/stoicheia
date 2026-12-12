import V1.Chain.Types

namespace V1.Chain

/-- One-way route check: a modified account may describe departures beyond E05
    and E06 (for example the additional arrangements of I.35). -/
def routeFindings (recDoc : Base.Value) (u : BookIUnit) (recRel : String)
    (e05 e06 : Array Finding) : Array Finding := Id.run do
  let route := (valField? recDoc "route").getD (.dict #[])
  let kind := (valFieldStr? route "kind").getD ""
  if kind != "euclid" && kind != "modified" then
    return #[{ key := "route_kind:route.kind", msg := s!"{recRel}: route kind must be euclid or modified" }]
  if let some v := valField? route "length_reason" then
    if (valStr? v).isNone then
      return #[{ key := "route_malformed:route.length_reason", msg := s!"{recRel}: length_reason must be a string" }]
  if let some v := valField? recDoc "passage" then
    let some ps := valList? v
      | return #[{ key := "route_malformed:passage", msg := s!"{recRel}: passage must be an array of tables" }]
    for p in ps do
      if (valDict? p).isNone then
        return #[{ key := "route_malformed:passage", msg := s!"{recRel}: passage must be an array of tables" }]
      if (valFieldStr? p "kind").isNone || (trimStr ((valFieldStr? p "kind").getD "")).isEmpty then
        return #[{ key := "route_malformed:passage.kind", msg := s!"{recRel}: passage.kind must be a nonempty string" }]
  let listed := match valField? route "citation_departures" with
    | none => false
    | some v => (valList? v).map (!·.isEmpty) |>.getD true
  let length := !(trimStr ((valFieldStr? route "length_reason").getD "")).isEmpty
  let different := ((valField? recDoc "passage" >>= valList?).getD #[]).any fun p =>
    (valFieldStr? p "kind") == some "different"
  if kind == "euclid" && (listed || length || different || !e05.isEmpty || !e06.isEmpty) then
    return #[{ key := s!"route_euclid:{u.short}", msg := s!"{recRel}: euclid route has a departure, different passage, length reason or failing E05/E06 (expected 'modified')" }]
  return #[]

end V1.Chain
