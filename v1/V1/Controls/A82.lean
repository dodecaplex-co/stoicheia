import V1.Controls.X09

namespace V1.Controls.A82
open V1 V1.Chain V1.Controls
open V1.Controls.X09

/-! ## Core -/

/-- Part 1 remains an open gap and retains the same evidence and severity as numbered items. -/
def checkItem1Gaps (reports : Array GateReport) : Array Finding := Id.run do
  let mut fs := #[]
  for gr in reports do
    let path := "evidence/" ++ gr.path
    let doc := gr.report.document
    for x in arr doc "items" do
      if str x "item" == "1" then fs := fs.push (finding "item1_in_items" [path])
    if (valField? doc "items" >>= valDict?).any (fun xs => xs.any (·.1 == "1")) then
      fs := fs.push (finding "item1_in_items" [path])
    for g in arr doc "gaps" do
      if str g "item" != "1" then continue
      let a := hashAnchor (placeIdentity (str g "where"))
      if !(#["blocking", "material", "minor"].contains (str g "severity")) then
        fs := fs.push (finding "severity_missing" [path, a])
      if !required g #["where", "what"] then fs := fs.push (finding "evidence_missing" [path, a])
      if required g #["severity", "book", "where", "what", "close"] then
        let parsed := gr.report.gaps.filter fun p => p.item == "1" && p.where_ == trimStr (str g "where") && p.what == trimStr (str g "what")
        if parsed.isEmpty then fs := fs.push (finding "rejected" [path, a])
        if parsed.any (fun p => p.part != 1 || p.standing) then fs := fs.push (finding "wrong_part" [path, a])
  for i in [:reports.size] do
    for j in [i+1:reports.size] do
      for a in reports[i]!.report.gaps do
        for b in reports[j]!.report.gaps do
          if a.item == "1" && b.item == "1" && samePlace a.where_ b.where_ then
            fs := fs.push (finding "shared" [if hashAnchor (placeIdentity a.where_) < hashAnchor (placeIdentity b.where_) then hashAnchor (placeIdentity a.where_) else hashAnchor (placeIdentity b.where_)])
  return fs

def core (inp : CoreIn) : IO CoreOut := do
  match ← loadGateReports inp with
  | .error e => return .ofFindings #[e]
  | .ok reports =>
    let mut fs := checkItem1Gaps reports
    for gr in reports do
      if !gr.report.errors.isEmpty then fs := fs.push (inputMalformed ("evidence/" ++ gr.path) "invalid score report")
    return .ofFindings fs

private def plant (f k : String) : PlantDecl :=
  {check := "book_score_gaps", fixture := "testdata/chain/A-82/" ++ f, target := "wholebook:I", key := k}

def control : Control := {
  id := "A-82", family := "edition", scope := "book", control := "Part-1 gap parsing and shared-gap refusal"
  redWhen := "part-1 evidence is lost or a part-1 gap is shared", upstream := "book reports", release := "v1"
  edges := #[{id := "book_score_gaps", fromPats := #["book:I", "evidence", "policy", "evaluation", "rubric", "readfolder:I"], toPat := "wholebook:I", check := "book_score_gaps", status := .built, order := 740}]
  routes := #[{check := "book_score_gaps", clean := "testdata/chain/A-82/clean", plant := "testdata/chain/A-82/plant-shared", target := "wholebook:I", key := "shared:" ++ hashAnchor (placeIdentity "book/I/12.md")}]
  plants := #[
    plant "plant-numeric-hash" ("shared:" ++ hashAnchor (placeIdentity "book/i/numeric-311.md")),
    plant "plant-capture-reordered" ("shared:" ++ hashAnchor (placeIdentity "book/I/12.md")),
    plant "plant-no-severity" ("severity_missing:evidence/reads/book/opus.md:" ++ hashAnchor (placeIdentity "book/I/12.md")),
    plant "plant-in-items" "item1_in_items:evidence/reads/book/opus.md",
    plant "plant-missing" "input_missing:evidence/reads/book/astra.md",
    plant "plant-unreadable" "input_unreadable:evidence/reads/book/astra.md",
    plant "plant-empty" "input_empty:evidence/reads/book/astra.md",
    plant "plant-malformed" "input_malformed:evidence/reads/book/astra.md"
  ]
  inputs := #["--evidence:reads/book", "--evidence:wholebook/I/MANIFEST.toml", "--policy:READ-COPY.toml", "--policy:READERS.toml"]
  causes := #["shared", "severity_missing", "evidence_missing", "item1_in_items", "rejected", "wrong_part", "read_copy_policy_changed", "read_manifest_mismatch", "absent", "duplicate_role", "unknown_role", "family_mismatch", "scope_not_whole_book", "unapproved_model"]
  cores := #[("book_score_gaps", .global core)]
}
end V1.Controls.A82

/-! ## Adapter -/
-- Tier file: All derives the edge adapter from control.cores.
