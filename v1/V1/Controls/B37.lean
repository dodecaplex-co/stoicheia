import V1.Controls.E19

namespace V1.Controls.B37
open V1 V1.Chain V1.Controls

/-! ## Core -/

def recordCovered (es : Array V1.Exclusion) (unit : String) (path : Array String) : Bool :=
  es.any fun e => e.target == "record" && e.kind.isEmpty && e.applies unit &&
    e.keys.any (fun key => (key.splitOn ".").isPrefixOf path.toList)

private def fieldAnchor (path : Array String) : String :=
  let text := String.intercalate "." path.toList
  if (anchorForm? text).isSome && !text.contains ':' && !text.toList.any Char.isWhitespace then text else hashAnchor text

private def eligible (a : AuthorityTable) (r : AuthorityRow) : Bool :=
  r.status == "in-force" && a.evalAt?.any (r.atInstant.le ·)

private def markerRetired (a : AuthorityTable) (id : String) : Bool :=
  let token := "normalize:" ++ id
  let owners := a.rows.filter (fun r => r.grants.contains token) |>.map (·.id)
  (a.grants token).isEmpty && a.rows.any (fun r => eligible a r && r.retires.any (fun t => t == token || owners.contains t))

private def rosterAllowed (a : AuthorityTable) (e : V1.Exclusion) (unit : String) : Bool :=
  let limited := e.units.isSome || a.rows.any (fun r => r.grants.any (·.startsWith ("normalize-roster:" ++ e.id ++ ":")))
  !limited || !(a.grants s!"normalize-roster:{e.id}:{unit}").isEmpty

private def markerAllowed (a : AuthorityTable) (e : V1.Exclusion) (unit : String) : Bool :=
  e.applies unit && !(a.grants ("normalize:" ++ e.id)).isEmpty && !markerRetired a e.id && rosterAllowed a e unit

private def boundProjection (controls : Array Control) (e : V1.Exclusion) : Bool :=
  controls.any fun c => c.id == e.boundBy && c.compared.any (·.input == "book/I/NN.md")

private def projectAllowed (controls : Array Control) (a : AuthorityTable) (e : V1.Exclusion) (unit : String) : Bool :=
  markerAllowed a e unit && e.target == "page" && !e.kind.isEmpty &&
    !(a.grants s!"normalize:{e.id}:project:{e.kind}").isEmpty && boundProjection controls e

private def grantFindings (controls : Array Control) (a : AuthorityTable) (es : Array V1.Exclusion) (u : BookIUnit) : Array Finding := Id.run do
  let mut fs := #[]
  for e in es do
    if !e.active then continue
    let id := E19.rulingAnchor e.id
    if markerRetired a e.id then fs := fs.push (E19.finding "retired_active" [id])
    if e.applies u.short && !rosterAllowed a e u.short then fs := fs.push (E19.finding "non_roster" [id])
    let marker := !(a.grants ("normalize:" ++ e.id)).isEmpty && !markerRetired a e.id
    if !e.kind.isEmpty then
      if !marker || (a.grants s!"normalize:{e.id}:project:{e.kind}").isEmpty then
        fs := fs.push (E19.finding "unauthorized_exclusion" [id, "project", e.kind])
      if !boundProjection controls e then fs := fs.push (E19.finding "unbound_projection" [id, e.kind])
    else if e.target == "record" then
      for key in e.keys do
        if !marker || (a.grants s!"normalize:{e.id}:record:{key}").isEmpty then
          fs := fs.push (E19.finding "unauthorized_exclusion" [id, fieldAnchor (key.splitOn ".").toArray])
    else
      let anchor := hashAnchor e.linePrefix
      if !marker || (a.grants s!"normalize:{e.id}:page:{anchor}").isEmpty then
        fs := fs.push (E19.finding "unauthorized_exclusion" [id, anchor])
  return fs

partial def leaves (v : Base.Value) (path : Array String := #[]) : Array (Array String × Base.Value) :=
  match v with
  | .dict ps => if ps.isEmpty then #[(path,v)] else ps.flatMap (fun (k,x) => leaves x (path.push (Base.text k)))
  | x => #[(path,x)]

private def replaceLeaf (v : Base.Value) (path : List String) (value : Base.Value) : Base.Value :=
  match path, v with
  | [], _ => value
  | key :: rest, .dict ps => .dict (ps.map fun (k,x) => (k, if Base.text k == key then replaceLeaf x rest value else x))
  | _, _ => v

private def different (v : Base.Value) : Base.Value :=
  match v with
  | .str s => Base.vs (Base.text s ++ "x")
  | .bool b => .bool (!b)
  | .int n => .int (n + 1)
  | .float n => .float (if n.isNaN || n.isInf || n == 0 then 1 else -n)
  | .list xs => .list (xs.push (xs[0]?.getD (Base.vs "x")))
  | .dict xs => .dict (xs.push (Base.str "bz_mutation", Base.vs "x"))
  | .null => .null

private def quote (s : String) : String := Base.text (Base.Json.dump (Base.vs s) {ascii := false})

partial def inlineToml (v : Base.Value) : Except String String := do
  match v with
  | .null => throw "opaque TOML datetime/time"
  | .str s => return quote (Base.text s)
  | .bool b => return if b then "true" else "false"
  | .int n => return toString n
  | .float n =>
    if n.isNaN then return "nan"
    if n.isInf then return if n < 0 then "-inf" else "inf"
    let s := toString n
    return if s.contains '.' || s.contains 'e' || s.contains 'E' then s else s ++ ".0"
  | .list xs => return "[" ++ String.intercalate ", " (← xs.toList.mapM inlineToml) ++ "]"
  | .dict ps =>
    let pairs ← ps.toList.mapM fun (k,x) => do return quote (Base.text k) ++ " = " ++ (← inlineToml x)
    return "{ " ++ String.intercalate ", " pairs ++ " }"

private def recordToml (v : Base.Value) : Except String String := do
  let some ps := valDict? v | throw "record is not a table"
  let lines ← ps.toList.mapM fun (k,x) => do return quote k ++ " = " ++ (← inlineToml x) ++ "\n"
  return String.join lines

/-- Exercise the strongest anchor projection the normalizer can make: one universal range per
    unowned link target. This is a file-level authorization test, not an alternative R(u).
    Actual declaration ranges can only retain more anchor bytes than this witness. -/
def maximalProjection (u : BookIUnit) (page : String) : PageProjection := Id.run do
  let mut files : Array String := #[]
  let mut limit := 100
  for line in page.splitOn "\n" do
    for link in pageLeanLinks line do
      if !notOwnedBy u link.file then continue
      if !files.contains link.file then files := files.push link.file
      let digits := String.ofList ((link.anchor.toList.drop 1).takeWhile Char.isDigit)
      limit := max limit ((digits.toNat?.getD 0 + 1) * 10)
  let ranges := files.map fun file => ({
    name := "Elements.NormalizationWitness", kind := "def",
    module := (String.ofList (file.toList.take (file.length - 5))).replace "/" ".",
    typeUses := #[], valueUses := #[], range? := some (0,limit), typeStr := "Nat" } : GraphNode)
  return { owned := ownedLean u, ranges }

private def projectAt (proj : PageProjection) (kind : String) (rests : Bool) (line : String) (point : Nat) : Bool := Id.run do
  let a := line.toList.toArray
  let links := pageLeanLinks line
  if kind == "anchor_to_name" then
    for link in links do
      if !proj.notOwned link.file || !link.anchor.startsWith "L" then continue
      let digits := (link.anchor.toList.drop 1).takeWhile Char.isDigit
      if digits.isEmpty then continue
      let start := link.stop - 1 - link.anchor.length
      if start <= point && point < link.stop - 1 then return true
    return false
  if !rests || !line.startsWith "- " then return false
  let some first := links[0]? | return false
  if !proj.notOwned first.file then return false
  let mut colon := first.stop
  while colon + 1 < a.size && !(a[colon]! == ':' && a[colon + 1]! == ' ') do colon := colon + 1
  if colon + 1 >= a.size then return false
  if kind == "rests_on_doc" then return colon + 2 <= point && point <= a.size
  if kind != "rests_on_marks" then return false
  let marked := links.filter (fun l => l.start >= first.stop && l.stop <= colon)
  let mut previous : Option PageLeanLink := none
  for link in marked do
    if proj.notOwned link.file then
      if link.start <= point && point < link.stop then return true
      if let some prev := previous then
        let between := String.ofList (a.extract prev.stop link.start).toList
        if #[", ", " and ", ", and "].contains between && prev.stop <= point && point < link.start then return true
      previous := some link
    else previous := none
  if let some last := previous then
    let tail := String.ofList (a.extract last.stop colon).toList
    if let some width := lemmaCountTailLength tail then
      if last.stop <= point && point < last.stop + width then return true
  return false

private def allowedAt (controls : Array Control) (auth : AuthorityTable) (es : Array V1.Exclusion)
    (u : BookIUnit) (proj : PageProjection) (rests : Bool) (line : String) (point : Nat) : Bool :=
  es.any fun e =>
    if e.target != "page" || !e.applies u.short then false
    else if e.kind.isEmpty then
      markerAllowed auth e u.short && !(auth.grants s!"normalize:{e.id}:page:{hashAnchor e.linePrefix}").isEmpty && line.startsWith e.linePrefix
    else projectAllowed controls auth e u.short && projectAt proj e.kind rests line point

private def authorizedRecord (auth : AuthorityTable) (es : Array V1.Exclusion) (unit : String) (path : Array String) : Bool :=
  es.any fun e => e.target == "record" && e.kind.isEmpty && markerAllowed auth e unit &&
    e.keys.any (fun key => (key.splitOn ".").isPrefixOf path.toList && !(auth.grants s!"normalize:{e.id}:record:{key}").isEmpty)

/-- B-37's one per-unit, per-key record grant (job 2's `Seam.setAside` calls this; no second reading). -/
def recordGranted (auth : AuthorityTable) (es : Array V1.Exclusion) (unit key : String) : Bool :=
  authorizedRecord auth es unit (key.splitOn ".").toArray

def core (controls : Array Control) (inp : CoreIn) (u : BookIUnit) : IO CoreOut := do
  let auth ← match ← inp.authority with | .error f => return CoreOut.ofFindings #[f] | .ok a => pure a
  let es ← match ← E19.readNormalization inp true with | .error f => return CoreOut.ofFindings #[f] | .ok e => pure e
  let mut fs := grantFindings controls auth es u
  let recRel := s!"review/I/{pad2 u.num}.toml"
  let pageRel := s!"book/I/{pad2 u.num}.md"
  let record ← match ← inp.readDeclared recRel with | .error f => return CoreOut.ofFindings (fs.push f) | .ok s => pure s
  let page ← match ← inp.readDeclared pageRel with | .error f => return CoreOut.ofFindings (fs.push f) | .ok s => pure s
  let value ← match parseTomlStr record with
    | .error e => return CoreOut.ofFindings (fs.push (inputMalformed recRel e))
    | .ok v => pure v
  let fields := leaves value
  if fields.isEmpty || fields.all (fun p => p.1.isEmpty) || (trimStr page).isEmpty then
    return CoreOut.ofFindings (fs.push (inputEmpty (if (trimStr page).isEmpty then pageRel else recRel) "empty normalization input"))
  let original := recordTextForm es u.short record
  -- The shared TOML value model erases date/time scalars; reject that loss before
  -- serializing another leaf can accidentally hide which field caused it.
  for (path, old) in fields do
    if opaqueTomlScalar old && !authorizedRecord auth es u.short path then
      fs := fs.push (E19.finding "ignored_byte" ["record", fieldAnchor path])
  if let .error e := original then
    return CoreOut.ofFindings (fs.push (inputMalformed recRel e))
  for (path, old) in fields do
    let allowed := authorizedRecord auth es u.short path
    if opaqueTomlScalar old then
      if !allowed then fs := fs.push (E19.finding "ignored_byte" ["record", fieldAnchor path])
      continue
    let changed ← match recordToml (recordValueProjection es u.short (replaceLeaf value path.toList (different old))) with
      | .error e => return CoreOut.ofFindings (fs.push (inputMalformed recRel e))
      | .ok s => pure s
    let digest := recordTextForm es u.short changed
    if original.toOption.isSome && original.toOption == digest.toOption && !allowed then
      fs := fs.push (E19.finding "ignored_byte" ["record", fieldAnchor path])
  let proj := maximalProjection u page
  let baseHash := (pageFormDigest es proj u.short page.toUTF8).toOption
  let lines := (page.splitOn "\n").toArray
  let mut rests := false
  for i in [:lines.size] do
    let line := lines[i]!
    if line.startsWith "## " then rests := trimStr line == "## What it rests on"
    let chars := line.toList.toArray
    for j in [:chars.size + 1] do
      let changed := if j == chars.size then line ++ "x" else
        String.ofList ((chars.set! j (if chars[j]!.isDigit then (if chars[j]! == '9' then '8' else '9') else if chars[j]! == 'x' then 'y' else 'x')).toList)
      let mutated := String.intercalate "\n" ((lines.set! i changed).toList)
      let digest := (pageFormDigest es proj u.short mutated.toUTF8).toOption
      if baseHash.isSome && baseHash == digest && !allowedAt controls auth es u proj rests line j then
        let key := mkKey "ignored_byte" ["page", hashAnchor line]
        if !fs.any (·.key == key) then fs := fs.push { key, msg := "page mutation outside every granted span was ignored" }
  return CoreOut.ofFindings fs

def control (controls : Array Control) : Control := {
  id := "B-37", family := "read", scope := "unit"
  control := "Only eligible normalization exclusions and bound page projections may ignore bytes"
  redWhen := "unauthorized, retired or unbound normalization, or an ungranted byte ignored"
  upstream := "record, page, unit ownership, normalization policy and authority", release := "v1"
  edges := #[{
    id := "read_normalization", fromPats := #["record:u", "page:u", "policy", "evaluation", "index"],
    toPat := "clear:u", check := "read_normalization", status := .built, order := 1620 }]
  routes := #[{
    check := "read_normalization", clean := "testdata/chain/B-37/clean", plant := "testdata/chain/B-37/b37-items",
    target := "clear:I.1", key := "unauthorized_exclusion:R381.2:review.items" }]
  plants := #[
    { check := "read_normalization", fixture := "testdata/chain/B-37/b37-roster", target := "clear:I.2", key := "non_roster:R455.4" },
    { check := "read_normalization", fixture := "testdata/chain/B-37/b37-retired", target := "clear:I.1", key := "retired_active:R381.2" },
    { check := "read_normalization", fixture := "testdata/chain/B-37/b37-projection-unbound", target := "clear:I.1", key := "unbound_projection:R626.6:anchor_to_name" },
    { check := "read_normalization", fixture := "testdata/chain/B-37/b37-items-p1", target := "clear:I.1", key := "unauthorized_exclusion:R622.5:review.items" },
    { check := "read_normalization", fixture := "testdata/chain/B-37/plant-authority-schema", target := "clear:I.1", key := "input_malformed:policy/AUTHORITY.toml" },
    { check := "read_normalization", fixture := "testdata/chain/B-37/b37-no-at", target := "clear:I.1", key := "input_missing:--at" },
    { check := "read_normalization", fixture := "testdata/chain/B-37/b37-future", target := "clear:I.1", key := "unauthorized_exclusion:R381.2:statement.fingerprint" },
    { check := "read_normalization", fixture := "testdata/chain/B-37/b37-fraction", target := "clear:I.1", key := "unauthorized_exclusion:R381.2:statement.fingerprint" },
    { check := "read_normalization", fixture := "testdata/chain/B-37/b37-reordered", target := "clear:I.1", key := "unauthorized_exclusion:R381.2:review.items" },
    { check := "read_normalization", fixture := "testdata/chain/B-37/b37-date", target := "clear:I.1", key := "ignored_byte:record:review.when" }
    , { check := "read_normalization", fixture := "testdata/chain/B-37/b37-decimal", target := "clear:I.1", key := "unauthorized_exclusion:R381.2:h548108961358" }
  ]
  inputs := #["review/I/NN.toml", "book/I/NN.md", "units/units.json", "--policy:NORMALIZATION.toml", "--policy:AUTHORITY.toml", "--at"]
  causes := #["unauthorized_exclusion", "non_roster", "retired_active", "ignored_byte", "unbound_projection"]
  cores := #[("read_normalization", .unit (core controls))]
}
end V1.Controls.B37

/-! ## Adapter -/
-- The registry binds this file core. Its registry argument is supplied once by All.
