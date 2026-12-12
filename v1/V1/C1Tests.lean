import V1.Chain.Checks
import V1.Cut

namespace V1.C1Tests
open V1.Chain

private def hash12 (s : String) : String :=
  String.ofList ((Base.Sha256.digest (Fidelity.norm s).toUTF8).toList.take 12)

private def edge (u : BookIUnit) : ConcreteEdge :=
  { key := "c1", id := "c1", fromNodes := #[], toNode := s!"proof:{u.short}",
    check := "proof_citations", status := .built, unit? := some u, label := "c1" }

private def ctxFor (tree : System.FilePath) (src : String) (refs : Array ConstRef)
    (n : Nat := 1) : IO ChainCtx := do
  let mod := s!"Elements.BookI.Prop{pad2 n}"
  IO.FS.createDirAll (tree / "Elements/BookI")
  IO.FS.writeFile (tree / s!"Elements/BookI/Prop{pad2 n}.lean") src
  return { (default : ChainCtx) with
    tree, work := tree / "work", units := #[{ num := n, short := s!"I.{n}", json := .dict #[] }],
    builtModules := #[mod], buildOk := true,
    propMetaMap := ({} : Std.HashMap Nat PropDeclMeta).insert n { exists_ := true, selEndLine := 1, endLine := 1000 },
    propElabMap := ({} : Std.HashMap Nat PropElabInfo).insert n { ok := true, constRefs := refs },
    exclusiveLemmas := ({} : Std.HashMap String (Array ExclusiveLemma)).insert s!"I.{n}" #[] }

private def writeRecord (tree : System.FilePath) (txt : String) (n : Nat := 1) : IO Unit := do
  IO.FS.createDirAll (tree / "review/I")
  IO.FS.writeFile (tree / s!"review/I/{pad2 n}.toml") txt

private def hasKey (r : EdgeResult) (key : String) : Bool :=
  match r with | .fail fs => fs.any (·.key == key) | _ => false

private def report (name : String) (ok : Bool) (key : String) (r : EdgeResult) : IO Nat := do
  IO.println s!"  {if ok then "PASS" else "FAIL"} c1.{name} key={key} result={repr r}"
  return if ok then 0 else 1

/-- Deterministic core plants use copied elaboration facts; the L4 chain independently
    exercises the same adapters with freshly compiled InfoTrees and certificate facts. -/
def run (base work : System.FilePath) : IO Nat := do
  let tree := work / "c1"
  let sentence := "Carry a construction cleanly."
  let key := s!"extra:{hash12 sentence}:Postulate2"
  let ctx ← ctxFor tree s!"-- {sentence}\nhave x := Elements.Postulate2\n" #[{ line := 2, name := "Elements.Postulate2" }]
  let u := ctx.units[0]!
  let e := edge u
  let route := "[route]\nkind = \"modified\"\n"
  let entry := s!"[[route.citation_departures]]\nkeys = [\"{key}\"]\nreason = \"The proof uses a production here.\"\n"
  let reasonAnchor := String.ofList ((Base.Sha256.digest "The proof uses a production here.".toUTF8).toList.take 12)
  let mut fails := 0
  writeRecord tree route
  let raw ← checkProofCitations ctx e
  fails := fails + (← report "unlisted" (hasKey raw key) key raw)
  writeRecord tree (route ++ entry)
  let listed ← checkProofCitations ctx e
  fails := fails + (← report "listed_clean" (listed == .pass) key listed)
  for (name, extra, want) in #[
      ("stale", entry.replace key "extra:000000000000:Postulate2", "departure_stale:extra:000000000000:Postulate2"),
      ("duplicate", entry ++ entry, "departure_duplicate:" ++ key),
      ("malformed", entry.replace "reason = \"The proof uses a production here.\"" "reason = \" \"", "departure_malformed:" ++ key),
      ("reason_ruling", entry.replace "production here." "production under R610.4.", "departure_reason_ruling:" ++ key),
      ("passage", entry ++ "passage = \"Absent passage\"\n", "departure_passage:" ++ key),
      ("bad_key", entry.replace key "extra:s1:Postulate2", "departure_malformed:extra:s1:Postulate2"),
      ("empty_key", entry.replace key "", "departure_malformed:" ++ reasonAnchor),
      ("missing_keys", entry.replace s!"keys = [\"{key}\"]\n" "", "departure_malformed:" ++ reasonAnchor),
      ("missing_reason", entry.replace "reason = \"The proof uses a production here.\"\n" "", "departure_malformed:" ++ key),
      ("key_whitespace", entry.replace key "extra:bad anchor:Postulate2", "departure_malformed:" ++ reasonAnchor)
    ] do
    writeRecord tree (route ++ extra)
    let r ← checkProofCitations ctx e
    fails := fails + (← report name (hasKey r want) want r)
  writeRecord tree (route ++ entry ++ "passage = \"Carry a construction\"\n[[passage]]\nat = \"Carry a construction\"\nkind = \"different\"\n")
  let shared ← checkProofCitations ctx e
  fails := fails + (← report "shared_passage_clean" (shared == .pass) key shared)
  writeRecord tree (route ++ entry ++ "[[route.citation_departures]]\nkeys = [\"missing:111111111111:Postulate1\"]\nreason = \"Another step.\"\n")
  let mixed ← checkProofCitations ctx e
  fails := fails + (← report "listed_does_not_hide_stale" (hasKey mixed "departure_stale:missing:111111111111:Postulate1" && !hasKey mixed key) "departure_stale:missing:111111111111:Postulate1" mixed)
  let unlistedKey := s!"extra:{hash12 sentence}:Postulate3"
  let mixedCtx ← ctxFor tree s!"-- {sentence}\nhave x := step\nhave y := step\n"
    #[{ line := 2, name := "Elements.Postulate2" }, { line := 3, name := "Elements.Postulate3" }]
  writeRecord tree (route ++ entry)
  let unlistedMixed ← checkProofCitations mixedCtx e
  fails := fails + (← report "mixed_unlisted" (hasKey unlistedMixed unlistedKey && !hasKey unlistedMixed key) unlistedKey unlistedMixed)
  writeRecord tree (route ++ (entry.replace key "") ++ (entry.replace key ""))
  let repeatedEmpty ← checkProofCitations ctx e
  let stableEmpty := match repeatedEmpty with
    | .fail fs => hasKey repeatedEmpty ("departure_malformed:" ++ reasonAnchor) &&
        fs.all (fun f => !(f.key.splitOn ":").any String.isEmpty && !f.key.toList.any Char.isWhitespace)
    | _ => false
  fails := fails + (← report "repeated_empty_keys" stableEmpty ("departure_malformed:" ++ reasonAnchor) repeatedEmpty)
  -- Unrelated earlier sentences and blank lines cannot move the hash anchor.
  writeRecord tree route
  let moved ← ctxFor tree s!"\n-- An unrelated sentence.\n-- {sentence}\nhave x := Elements.Postulate2\n" #[{ line := 4, name := "Elements.Postulate2" }]
  let movedRes ← checkProofCitations moved e
  fails := fails + (← report "anchor_stable" (hasKey movedRes key) key movedRes)
  let empty ← ctxFor tree "exact True.intro\n" #[]
  let emptyRes ← checkProofCitations empty e
  fails := fails + (← report "empty_sentences" (hasKey emptyRes "input_empty:euclid_sentences") "input_empty:euclid_sentences" emptyRes)
  let clean ← ctxFor tree "-- A clean inference.\nexact True.intro\n" #[]
  writeRecord tree ""
  let emptyRec ← checkProofCitations clean e
  fails := fails + (← report "empty_record" (hasKey emptyRec "input_empty:review/I/01.toml") "input_empty:review/I/01.toml" emptyRec)
  for (name, record, green) in #[
      ("route_modified_clean", route, true),
      ("route_euclid_clean", "[route]\nkind = \"euclid\"\n", true),
      ("route_different", "[route]\nkind = \"euclid\"\n[[passage]]\nat = \"A clean inference\"\nkind = \"different\"\n", false),
      ("route_length", "[route]\nkind = \"euclid\"\nlength_reason = \"An additional case.\"\n", false),
      ("route_listed", "[route]\nkind = \"euclid\"\n" ++ entry, false),
      ("route_invalid", "[route]\nkind = \"unknown\"\n", false)
    ] do
    writeRecord tree record
    let r ← checkRecordRoute clean e
    let want := if name == "route_invalid" then "route_kind:route.kind" else "route_euclid:I.1"
    fails := fails + (← report name (if green then r == .pass else hasKey r want) want r)
  -- Back-reference permits only the nearest preceding explicit bracket's citation.
  for (name, cite) in #[("backref", "Prop16"), ("backref_wrong", "Prop20")] do
    let c ← ctxFor tree "-- An exterior angle is greater. [I. 16]\nhave x := Elements.BookI.Prop16\n-- For the same reason the other exterior angle is greater.\nhave y := step\n"
      #[{ line := 2, name := "Elements.BookI.Prop16" }, { line := 4, name := "Elements.BookI." ++ cite }]
    writeRecord tree route
    let r ← checkProofCitations c e
    let want := s!"extra:{hash12 "For the same reason the other exterior angle is greater."}:Prop20"
    fails := fails + (← report name (if name == "backref" then r == .pass else hasKey r want) want r)
  let c14 ← ctxFor tree "-- For, if BD is not in a straight line with BC, let BE be in a straight line with CB.\nhave x := Elements.Postulate2\n" #[{ line := 2, name := "Elements.Postulate2" }]
  let r14 ← checkProofCitations c14 e
  fails := fails + (← report "production_clean" (r14 == .pass) "Postulate2" r14)
  let c14bad := { c14 with propElabMap := c14.propElabMap.insert 1 { ok := true } }
  let r14bad ← checkProofCitations c14bad e
  let k14 := "missing:" ++ hash12 "For, if BD is not in a straight line with BC, let BE be in a straight line with CB." ++ ":Postulate2"
  fails := fails + (← report "production_missing" (hasKey r14bad k14) k14 r14bad)
  let split := "Through A let AG be drawn parallel to EC, and [I. 31] through C let CG be drawn parallel to EF."
  let c42 ← ctxFor tree "-- Through A let AG be drawn parallel to EC, and [I. 31]\nhave x := step\n-- through C let CG be drawn parallel to EF.\nhave y := step\n"
    #[{ line := 2, name := "Elements.BookI.Prop31" }, { line := 4, name := "Elements.BookI.Prop31" }]
  let r42 ← checkProofCitations c42 e
  fails := fails + (← report "split_bracket_clean" (r42 == .pass) ("extra:" ++ hash12 split ++ ":Prop31") r42)
  let c42bad := { c42 with propElabMap := c42.propElabMap.insert 1 { ok := true, constRefs := #[{ line := 2, name := "Elements.BookI.Prop31" }, { line := 4, name := "Elements.BookI.Prop30" }] } }
  let r42bad ← checkProofCitations c42bad e
  let k42 := "extra:" ++ hash12 split ++ ":Prop30"
  fails := fails + (← report "split_bracket_wrong_cite" (hasKey r42bad k42) k42 r42bad)
  let first := "Let ABC be an isosceles triangle having the side AB equal to the side AC;"
  let last := "and let the straight lines BD, CE be produced further in a straight line with AB, AC. [Post. 2]"
  let c5 ← ctxFor tree s!"-- {first}\nobtain h := step\n-- {last}\nexact h\n" #[{ line := 2, name := "Elements.Postulate1" }]
  let withGiven := { c5 with propElabMap := c5.propElabMap.insert 1 { ok := true, constRefs := #[{ line := 2, name := "Elements.Postulate1" }], postulate1Calls := #[{ line := 2, bothGiven := true, pt1 := "A", pt2 := "B" }] } }
  let k5 := "extra:" ++ hash12 (first ++ " " ++ last) ++ ":Postulate1"
  let miss5 := "missing:" ++ hash12 (first ++ " " ++ last) ++ ":Postulate2"
  writeRecord tree s!"{route}[[route.citation_departures]]\nkeys = [\"{miss5}\"]\nreason = \"The statement gives the produced points.\"\n"
  let r5 ← checkProofCitations withGiven e
  fails := fails + (← report "isosceles_given_clean" (r5 == .pass) k5 r5)
  let constructed := { withGiven with propElabMap := withGiven.propElabMap.insert 1 { ok := true, constRefs := #[{ line := 2, name := "Elements.Postulate1" }], postulate1Calls := #[{ line := 2, bothGiven := false, pt1 := "A", pt2 := "B" }] } }
  let r5bad ← checkProofCitations constructed e
  fails := fails + (← report "isosceles_constructed" (hasKey r5bad k5) k5 r5bad)
  let later ← ctxFor tree s!"-- {first}\nobtain h := step\n-- {last}\nexact h\n-- Let ABC be a triangle;\nobtain j := step\n"
    #[{ line := 2, name := "Elements.Postulate1" }, { line := 6, name := "Elements.Postulate1" }]
  let later := { later with propElabMap := later.propElabMap.insert 1 {
    ok := true,
    constRefs := #[{ line := 2, name := "Elements.Postulate1" }, { line := 6, name := "Elements.Postulate1" }],
    postulate1Calls := #[{ line := 2, bothGiven := true, pt1 := "A", pt2 := "B" }, { line := 6, bothGiven := true, pt1 := "A", pt2 := "B" }] } }
  let laterKey := "extra:" ++ hash12 "Let ABC be a triangle;" ++ ":Postulate1"
  let laterResult ← checkProofCitations later e
  fails := fails + (← report "isosceles_later_join" (hasKey laterResult laterKey) laterKey laterResult)
  -- E11: only an attached proved porism/companion can stand independently.
  let porism := "PORISM. From this it is manifest"
  let cp ← ctxFor tree s!"-- {porism}\n" #[]
  let facts := (parseJsonStr "{\"ref\":\"I.1\",\"attached\":[\"I.1 Por.\"]}").toOption.get!
  let pf := (parseJsonStr "{\"name\":\"BookI.Prop1.porism\",\"kind\":\"porism\",\"status\":\"proved\"}").toOption.get!
  let pc := { cp with
    factsOutcome := .pass,
    freshByRef := ({} : Std.HashMap String Base.Value).insert "I.1" facts |>.insert "I.1 Por." pf,
    envNames := ({} : Std.HashSet String).insert "Elements.BookI.Prop1.porism",
    theoremNames := ({} : Std.HashSet String).insert "Elements.BookI.Prop1.porism",
    entryWalked := ({} : Std.HashSet String).insert "I.1" }
  writeRecord tree s!"{route}[[passage]]\nat = \"{porism}\"\nkind = \"carried\"\nhelper = \"Prop1.porism\"\n"
  let pr ← checkRecordCarried pc e
  fails := fails + (← report "porism_clean" (pr == .pass) ("carried_empty:" ++ porism) pr)
  let bad := { pc with envNames := {} }
  let br ← checkRecordCarried bad e
  fails := fails + (← report "porism_missing" (hasKey br ("carried_empty:" ++ porism)) ("carried_empty:" ++ porism) br)
  let companionFacts := (parseJsonStr "{\"name\":\"BookI.Prop1.porism\",\"kind\":\"companion\",\"status\":\"proved\"}").toOption.get!
  let cc := { pc with freshByRef := pc.freshByRef.insert "I.1 Por." companionFacts }
  let cr ← checkRecordCarried cc e
  fails := fails + (← report "companion_clean" (cr == .pass) ("carried_empty:" ++ porism) cr)
  let unprovedFacts := (parseJsonStr "{\"name\":\"BookI.Prop1.porism\",\"kind\":\"porism\",\"status\":\"unproved\"}").toOption.get!
  let unproved := { pc with freshByRef := pc.freshByRef.insert "I.1 Por." unprovedFacts }
  let ur ← checkRecordCarried unproved e
  fails := fails + (← report "porism_unproved" (hasKey ur ("carried_empty:" ++ porism)) ("carried_empty:" ++ porism) ur)
  -- Public include file must ship both required files.
  let includes ← IO.FS.readFile (base / "book-I-include.txt")
  for rel in #["facts.json", "RELEASE-NOTES.md"] do
    let present := (includes.splitOn "\n").contains rel
    fails := fails + (← report ("include_" ++ rel) present ("cut_missing:" ++ rel) (if present then .pass else .fail #[{ key := "cut_missing:" ++ rel, msg := "absent from include list" }]))
  -- Exercise actual selection/copying using the two lines from the public list.
  let cutSrc := work / "c1-cut-source"
  IO.FS.createDirAll cutSrc
  IO.FS.writeFile (cutSrc / "facts.json") "{}\n"
  IO.FS.writeFile (cutSrc / "RELEASE-NOTES.md") "Book I edition.\n"
  let cutInclude := work / "c1-cut-include.txt"
  removePathRec (work / "c1-cut-out")
  IO.FS.writeFile cutInclude (String.intercalate "\n" ((includes.splitOn "\n").filter (fun s => s == "facts.json" || s == "RELEASE-NOTES.md")) ++ "\n")
  let (co, _) ← cutTree cutSrc cutInclude (work / "c1-cut-out")
  let cutOk := co == .pass && (← isRegularFile (work / "c1-cut-out/facts.json")) && (← isRegularFile (work / "c1-cut-out/RELEASE-NOTES.md"))
  fails := fails + (← report "cut_required_files" cutOk "cut_missing:required_files" (if cutOk then .pass else .fail #[{ key := "cut_missing:required_files", msg := "cut failed to ship required files" }]))
  return fails

end V1.C1Tests
