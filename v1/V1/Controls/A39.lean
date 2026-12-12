import V1.Controls.A13
import V1.Controls.X06

namespace V1.Controls.A39
open V1 V1.Chain V1.Controls A13

/-! ## Core -/

structure RequiredDoc where
  item : String
  paths : Array String
  anyPath : Bool
  present : Bool
  marker : String
  terms : Array String
  grant : String
  deriving Inhabited

def parseRequiredDocs (txt : String) : Except Finding (Array String × Array RequiredDoc) := do
  let a := "policy/REQUIRED-DOCS.toml"
  let doc ← toml a txt
  onlyKeys a doc #["schema", "scopes", "doc"]
  if valFieldStr? doc "schema" != some "stoicheia.required-docs/1" then throw (inputMalformed a "schema")
  let scopes ← strings a doc "scopes"
  if scopes != #["I"] then throw (inputMalformed a "v1 requires exactly Book I scope")
  let rows ← arr a doc "doc"
  if rows.isEmpty then throw (inputEmpty a "no required documents")
  let mut docs := #[]
  for r in rows do
    onlyKeys a r #["item", "paths_any", "paths_all", "must", "marker", "terms", "unless_grant"]
    let item ← str a r "item"
    if (keyLint ("absent:" ++ item)).isSome then throw (inputMalformed a "invalid item id")
    let itemParts := (String.ofList (item.toList.drop 1)).splitOn "."
    if !item.startsWith "R" || itemParts.any (fun s => s.isEmpty || !s.toList.all Char.isDigit) then throw (inputMalformed a "invalid ledger item")
    let anyPath := (valField? r "paths_any").isSome
    if anyPath == (valField? r "paths_all").isSome then throw (inputMalformed a "one path selector required")
    let paths ← strings a r (if anyPath then "paths_any" else "paths_all")
    if paths.isEmpty || !unique paths || paths.any (!canonical ·) then throw (inputMalformed a "invalid paths")
    let must ← str a r "must"
    if must != "present" && must != "absent" then throw (inputMalformed a "invalid must")
    for k in #["marker", "unless_grant"] do
      if (valField? r k).isSome && (valFieldStr? r k).isNone then throw (inputMalformed a "nonstring optional field")
    let marker := (valFieldStr? r "marker").getD ""
    let terms ← if (valField? r "terms").isSome then strings a r "terms" else pure #[]
    let grant := (valFieldStr? r "unless_grant").getD ""
    if marker.isEmpty && !terms.isEmpty then throw (inputMalformed a "terms need a passage marker")
    if must == "absent" && !isGrantForm grant then throw (inputMalformed a "absent row needs a grant")
    if docs.any (fun d => d.item == item) then throw (inputMalformed a "duplicate item")
    docs := docs.push { item, paths, anyPath, present := must == "present", marker, terms, grant }
  return (scopes, docs)

private def markerBodies (text marker : String) : Except String (Array String) :=
  if marker == "claim:postulate2-derivable:*" then
    let (cs, fs) := scanClaims "docs/FORMALIZATION.md" text
    if !fs.isEmpty then .error "malformed claim" else .ok (cs.map (·.paragraph))
  else findMarkedPassages text marker

def core (inp : CoreIn) : IO CoreOut := do
  -- Every route invokes the frozen authority validator, including those with no absent article today.
  if let .error e ← readPolicy inp "AUTHORITY.toml" then return red e
  let authority ← match ← inp.authority with
    | .error e => return red e
    | .ok a => pure a
  let (scopes, docs) ← match ← readPolicy inp "REQUIRED-DOCS.toml" with
    | .error e => return red e
    | .ok txt => match parseRequiredDocs txt with
      | .error e => return red e
      | .ok d => pure d
  let rules ← match ← X06.readInclude inp with
    | .error e => return red e
    | .ok (_, txt, anchor) => match parseIncludeText txt with
      | .error _ => return red (inputMalformed anchor "invalid include list")
      | .ok r => pure r
  let mut fs := #[]
  for doc in docs do
    if !doc.present then
      for p in doc.paths do
        let presentPath ← try
          let _ ← (inp.tree / p).symlinkMetadata
          pure true
        catch _ => pure false
        if (presentPath || includedBy rules p) && (authority.grants doc.grant).isEmpty then
          fs := fs.push (finding "unauthorized" [doc.item, pathAnchor p])
      continue
    let mut found := #[]
    for p in doc.paths do
      match ← readTree inp p with
      | .error e =>
        if e.key.startsWith "input_missing:" then
          if !doc.anyPath then
            fs := fs.push e
            fs := fs.push (finding "absent" [doc.item, pathAnchor p])
        else fs := fs.push e
      | .ok txt => found := found.push (p, txt)
    if doc.anyPath && found.isEmpty then
      fs := fs.push (inputMissing (pathAnchor doc.paths[0]!) "all required alternatives absent")
      fs := fs.push (finding "absent" [doc.item, pathAnchor doc.paths[0]!])
    let mut totalMarkers := 0
    for (p, txt) in found do
      if !includedBy rules p then fs := fs.push (finding "not_in_cut" [doc.item, pathAnchor p])
      if doc.marker.isEmpty then continue
      if doc.marker == "scope:<book>" then
        for b in scopes do
          match findMarkedPassages txt ("scope:" ++ b) with
          | .error _ => fs := fs.push (finding "dup_marker" [doc.item, pathAnchor p])
          | .ok bodies =>
            if bodies.size > 1 then fs := fs.push (finding "dup_marker" [doc.item, pathAnchor p])
            else if bodies.isEmpty || (norm bodies[0]!).isEmpty then fs := fs.push (finding "no_marker" [doc.item])
      else
        match markerBodies txt doc.marker with
        | .error _ => fs := fs.push (finding "dup_marker" [doc.item, pathAnchor p])
        | .ok bodies =>
          totalMarkers := totalMarkers + bodies.size
          if bodies.size > 1 then fs := fs.push (finding "dup_marker" [doc.item, pathAnchor p])
          if (!doc.anyPath && bodies.isEmpty) || bodies.any (fun b => (norm b).isEmpty) then fs := fs.push (finding "no_marker" [doc.item])
          for body in bodies do
            for term in doc.terms do
              if !containsSub body.toLower term.toLower then fs := fs.push (finding "missing_term" [doc.item, if (anchorForm? term).isSome then term else hashAnchor term])
    if doc.anyPath && !doc.marker.isEmpty then
      if totalMarkers == 0 then fs := fs.push (finding "no_marker" [doc.item])
      if totalMarkers > 1 then fs := fs.push (finding "dup_marker" [doc.item, pathAnchor doc.paths[0]!])
  -- Scope blocks are checked even when a policy row without a marker happens to name README.
  match ← readTree inp "README.md" with
  | .error e => fs := fs.push e
  | .ok txt =>
    for rest in (txt.splitOn "<!-- scope:").drop 1 do
      let b := ((rest.splitOn " -->").headD "")
      if !scopes.contains b then fs := fs.push (finding "wrong_scope" ["README.md", if (anchorForm? b).isSome then b else hashAnchor b])
  return CoreOut.ofFindings fs

def control : Control := {
  id := "A-39", family := "documents", scope := "release", control := "Required public documents and disclosures",
  redWhen := "a required disclosure or cut document is absent, or an unauthorized one present", upstream := "public documents, policy, cut list", release := "v1"
  edges := #[{ id := "required_docs", fromPats := #["public-docs", "axioms-doc", "commentary:u", "policy", "evaluation", "checker", "facts", "index"], toPat := "release:v1", check := "required_docs", status := .built, order := 1220 }]
  routes := #[{ check := "required_docs", clean := "testdata/chain/A-39/clean", plant := "testdata/chain/A-39/plant-hilbert", target := "release:v1", key := "no_marker:R304.1" }]
  plants := #[
    { check := "required_docs", fixture := "testdata/chain/A-39/plant-input-unreadable", target := "release:v1", key := "input_unreadable:README.md" },
    { check := "required_docs", fixture := "testdata/chain/A-39/plant-article", target := "release:v1", key := "unauthorized:R094.4:docs/how-it-is-built.md" },
    { check := "required_docs", fixture := "testdata/chain/A-39/plant-scope", target := "release:v1", key := "wrong_scope:README.md:II" },
    { check := "required_docs", fixture := "testdata/chain/A-39/plant-term", target := "release:v1", key := "missing_term:R301.2:Mumma" },
    { check := "required_docs", fixture := "testdata/chain/A-39/plant-authority-schema", target := "release:v1", key := "input_malformed:policy/AUTHORITY.toml" },
    { check := "required_docs", fixture := "testdata/chain/A-39/plant-no-at", target := "release:v1", key := "input_missing:--at" },
    { check := "required_docs", fixture := "testdata/chain/A-39/plant-policy-missing", target := "release:v1", key := "input_missing:policy/REQUIRED-DOCS.toml" },
    { check := "required_docs", fixture := "testdata/chain/A-39/plant-policy-reordered", target := "release:v1", key := "no_marker:R304.1" }
  ]
  inputs := #["README.md", "AXIOMS.md", "RELEASE-NOTES.md", "docs/FORMALIZATION.md", "mishnah/I/NN.md", "reading/I/NN.md", "facts.json", "--checker:book-I-include.txt", "v1/book-I-include.txt", "--policy:REQUIRED-DOCS.toml", "--policy:AUTHORITY.toml", "--at"]
  causes := #["absent", "not_in_cut", "no_marker", "dup_marker", "missing_term", "unauthorized", "wrong_scope"]
  cores := #[("required_docs", .global core)]
}
end V1.Controls.A39

/-! ## Adapter -/
