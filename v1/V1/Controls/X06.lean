import V1.Controls.A13
import V1.Cut
import V1.Scan

namespace V1.Controls.X06
open V1 V1.Chain V1.Controls A13

/-! ## Core -/

-- A production cut always uses the installed checker's reviewed selection, never candidate-supplied rules.
-- Fixture mode explicitly permits the miniature fixture's local selection, as it permits its local binder map.
def readInclude (inp : CoreIn) : IO (Except Finding (System.FilePath × String × String)) := do
  if inp.fixtureMode then
    return (← readTree inp "v1/book-I-include.txt").map fun txt => (inp.tree / "v1/book-I-include.txt", txt, "v1/book-I-include.txt")
  let some install ← checkerInstallRoot? | return .error (inputMissing "--checker" "cannot locate installed checker")
  return (← readAt install "book-I-include.txt" "checker/book-I-include.txt").map fun txt =>
    (install / "book-I-include.txt", txt, "checker/book-I-include.txt")

-- Reused by A-69 so its digest is of precisely the cut which X06 scans.
-- Installation lookup is the frozen IO.appPath helper; no cwd or candidate fallback.
def withCut {α : Type} (inp : CoreIn) (workName : String)
    (action : System.FilePath → IO (Except Finding α)) : IO (Except Finding α) := do
  let (includePath, includeText, includeAnchor) ← match ← readInclude inp with
    | .error e => return .error e
    | .ok s => pure s
  let rules ← match parseIncludeText includeText with
    | .error _ => return .error (inputMalformed includeAnchor "invalid include list")
    | .ok r => pure r
  for (pat, raw) in rules do
    if !pat.exclusion && !raw.contains '*' then
      if let .error e ← readTree inp raw then return .error e
  let entries ← try walkTreeEntries inp.tree defaultSkipDirs catch _ =>
    return .error (inputUnreadable includeAnchor "cannot enumerate cut inputs")
  for (rel, kind) in entries do
    if includedBy rules rel then
      if kind != .file then return .error (inputUnreadable (pathAnchor rel) "nonregular selected cut input")
      try
        let _ ← IO.FS.readBinFile (inp.tree / rel)
      catch _ => return .error (inputUnreadable (pathAnchor rel) "unreadable selected cut input")
  let some install ← checkerInstallRoot? | return .error (inputMissing "--checker" "cannot locate installed checker")
  let work := install / ".control-work" / workName
  if ← pathsOverlapOrSame inp.tree work then return .error (inputUnreadable "v1/book-I-include.txt" "workspace overlaps tree")
  -- A stale interrupted work folder is discarded, and all exit paths remove this run's folder.
  removePathRec work
  try
    IO.FS.createDirAll work
    let (outcome, _) ← cutTree inp.tree includePath (work / "cut")
    if outcome != .pass then
      removePathRec work
      return .error (finding "cut_invalid" ["include"] "public cut refused")
    let result ← action (work / "cut")
    removePathRec work
    return result
  catch _ =>
    removePathRec work
    return .error (inputUnreadable "v1/book-I-include.txt" "cannot stage public cut")

def core (inp : CoreIn) : IO CoreOut := do
  let words ← match ← readPolicy inp "PRIVATE-WORDS.toml" with
    | .error e => return red e
    | .ok txt => match parsePrivateWords txt with
      | .error e => return red (if e == "empty words" then inputEmpty "policy/PRIVATE-WORDS.toml" e else inputMalformed "policy/PRIVATE-WORDS.toml" e)
      | .ok w => pure w
  for rel in #["SCAN-NAMES.txt", "SCAN-ALLOW.tsv"] do
    if let .error e ← readPolicy inp rel then return red e
  let some policy := inp.policy? | return red (inputMissing "--policy" "no scan policy")
  let names ← match ← parseNamesFile (policy / "SCAN-NAMES.txt") with
    | .error _ => return red (inputMalformed "policy/SCAN-NAMES.txt" "invalid scanner names")
    | .ok n => pure n
  let allow ← match ← parseAllowFile (policy / "SCAN-ALLOW.tsv") with
    | .error _ => return red (inputMalformed "policy/SCAN-ALLOW.tsv" "invalid scanner allow rows")
    | .ok a => pure a
  let result ← withCut inp "X06" fun cut => do
    let (_, raw) ← scanWalk cut "" names 0 #[] words
    let (unexcused, _) := applyAllow allow raw.toList
    let mut fs := #[]
    for f in unexcused do
      if f.kind == .ruling || f.kind == .factory then
        let txt ← match ← readUtf8File (cut / f.file) with
          | .error _ => return .error (inputUnreadable f.file "cannot read cut text")
          | .ok t => pure t
        let line := ((txt.replace "\r\n" "\n").splitOn "\n").getD (f.line-1) ""
        -- Hash the line's bytes, never a line number or a whole finding key.
        let cause := if f.kind == .ruling then "ruling_id" else "factory_word"
        let hit := (publicWordHits line words).find? (fun (k, _) => k == f.kind)
        fs := fs.push (finding cause [pathAnchor f.file, hashAnchor line] s!"{f.file}:{f.line}: {(hit.map (·.2)).getD ""}")
      else
        fs := fs.push (finding "private_data" [pathAnchor f.file, f.kind.toString] s!"{f.file}:{f.line}: {f.kind.toString}")
    return .ok (CoreOut.ofFindings fs)
  match result with
  | .error e => return red e
  | .ok out => return out

def control : Control := {
  id := "X06", family := "release", scope := "release", control := "Public cut honours include list and contains no private words",
  redWhen := "cut fails or its bytes contain private data, ruling ids or factory words", upstream := "cut, scanner policy", release := "v1"
  edges := #[{ id := "public_words", fromPats := #["book:I", "public-docs", "checker", "policy", "evidence", "facts", "certificate", "graph", "index", "text:u", "proof:u", "record:u", "page:u", "commentary:u", "figures:u", "foundations", "overlaps", "companions", "axioms-doc"], toPat := "release:v1", check := "public_words", status := .built, order := 1240 }]
  routes := #[
    { check := "public_words", clean := "testdata/chain/X06/clean", plant := "testdata/chain/X06/plant-ruling-id", target := "release:v1", key := "ruling_id:review/I/01.toml:hee25201bbf48" },
    { check := "public_words", clean := "testdata/chain/X06/clean", plant := "testdata/chain/X06/plant-factory-word", target := "release:v1", key := "factory_word:review/I/01.toml:h26c2137571a5" }
  ]
  plants := #[
    { check := "public_words", fixture := "testdata/chain/X06/plant-input-unreadable", target := "release:v1", key := "input_unreadable:policy/PRIVATE-WORDS.toml" },
    { check := "public_words", fixture := "testdata/chain/X06/plant-allow-stale", target := "release:v1", key := "ruling_id:review/I/01.toml:h829cf8d74ca6" },
    { check := "public_words", fixture := "testdata/chain/X06/plant-policy-missing", target := "release:v1", key := "input_missing:policy/PRIVATE-WORDS.toml" },
    { check := "public_words", fixture := "testdata/chain/X06/plant-include-missing", target := "release:v1", key := "input_missing:v1/book-I-include.txt" },
    { check := "public_words", fixture := "testdata/chain/X06/plant-policy-reordered", target := "release:v1", key := "factory_word:review/I/01.toml:h26c2137571a5" }
  ]
  inputs := #["--checker:book-I-include.txt", "v1/book-I-include.txt", "review/I/NN.toml", "facts.json", "README.md", "--policy:PRIVATE-WORDS.toml", "--policy:SCAN-NAMES.txt", "--policy:SCAN-ALLOW.tsv", "all files selected by v1/book-I-include.txt"]
  causes := #["ruling_id", "factory_word", "private_data", "cut_invalid"]
  cores := #[("public_words", .global core)]
}
end V1.Controls.X06

/-! ## Adapter -/
