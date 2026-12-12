import V1.Controls.X06

namespace V1.Controls.A69
open V1 V1.Chain V1.Controls A13

/-! ## Core -/

/-! The one read copy, as A-59 (`readCopySha`) and X09 (`readCopyInventory`, `compareReadCopy`) define it: every regular
    file of the tree in byte order, the checker folder `v1/` and, in fixture mode, `.v1-inputs/` left out, the sign-off
    span of RELEASE-NOTES.md replaced by the policy's placeholder; its digest is SHA-256 of the `<sha256>  <path>` lines.
    The captured inventory of that copy (`evidence/reads/READ-SET-book-I.txt`) names the bytes that moved. One home
    for these at integration. -/

structure ReadCopyPolicy where
  pre : String
  post : String
  placeholder : String
  sha : String
  deriving Inhabited

def readCopyPolicy (inp : CoreIn) : IO (Except Finding ReadCopyPolicy) := do
  let a := "policy/READ-COPY.toml"
  let txt ← match ← readPolicy inp "READ-COPY.toml" with
    | .error e => return .error e
    | .ok t => pure t
  let result : Except Finding ReadCopyPolicy := do
    let p ← toml a txt
    onlyKeys a p #["path", "prefix", "suffix", "placeholder"]
    let path ← str a p "path"
    let pre ← str a p "prefix"
    let post ← str a p "suffix"
    let placeholder ← str a p "placeholder"
    if path != "RELEASE-NOTES.md" || #[pre, post, placeholder].any (fun s => s.contains '\n' || s.contains '\r') then
      throw (inputMalformed a "invalid read-copy definition")
    return { pre, post, placeholder, sha := Base.Sha256.digest txt.toUTF8 }
  return result

/-- RELEASE-NOTES.md with exactly its one sign-off span replaced; anything else is `read_copy_undefined`. -/
def anonymousNotes (p : ReadCopyPolicy) (txt : String) : Except Finding String := do
  let undefined := finding "read_copy_undefined" ["RELEASE-NOTES.md"]
  if (txt.splitOn p.pre).length != 2 || (txt.splitOn p.post).length != 2 then throw undefined
  let mut changed := 0
  let mut out := #[]
  for line in txt.splitOn "\n" do
    let cr := line.endsWith "\r"
    let body := if cr then String.ofList line.toList.dropLast else line
    if body.startsWith p.pre && body.endsWith p.post && body.length > p.pre.length + p.post.length then
      out := out.push (p.pre ++ p.placeholder ++ p.post ++ if cr then "\r" else "")
      changed := changed + 1
    else out := out.push line
  if changed != 1 then throw undefined
  return String.intercalate "\n" out.toList

/-- The read copy's inventory: `(path, sha256)` in byte order. Reads in memory; never writes in the candidate. -/
def readCopyInventory (inp : CoreIn) (p : ReadCopyPolicy) : IO (Except Finding (Array (String × String))) := do
  try
    let skips := defaultSkipDirs ++ (if inp.fixtureMode then [".v1-inputs"] else [])
    for (rel, kind) in ← walkTreeEntries inp.tree skips checkerRootSkipDirs do
      if !canonical rel then return .error (inputMalformed "./" "noncanonical read-copy file name")
      if kind != .file then return .error (inputUnreadable (pathAnchor rel) "nonregular read-copy entry")
    let files ← walkRegularFiles inp.tree skips checkerRootSkipDirs
    if !files.contains "RELEASE-NOTES.md" then
      return .error (inputMissing "RELEASE-NOTES.md" "read-copy sign-off file absent")
    let mut out := #[]
    for rel in files do
      let bytes ← if rel == "RELEASE-NOTES.md" then do
          let txt ← match ← readTree inp rel with
            | .error e => return .error e
            | .ok t => pure t
          match anonymousNotes p txt with
          | .error e => return .error e
          | .ok s => pure s.toUTF8
        else IO.FS.readBinFile (inp.tree / rel)
      out := out.push (rel, Base.Sha256.digest bytes)
    return .ok out
  catch _ => return .error (inputUnreadable "RELEASE-NOTES.md" "cannot enumerate or read the read copy")

def inventorySha (xs : Array (String × String)) : String :=
  Base.Sha256.digest (String.join (xs.toList.map fun (rel, dig) => dig ++ "  " ++ rel ++ "\n")).toUTF8

/-- The captured inventory (`evidence/reads/READ-SET-book-I.txt`), checked against the manifest's digest. -/
def capturedInventory (inp : CoreIn) : IO (Except Finding (Array (String × String))) := do
  let a := "evidence/reads/READ-SET-book-I.txt"
  let txt ← match ← readEvidence inp "reads/READ-SET-book-I.txt" with
    | .error e => return .error e
    | .ok t => pure t
  let mut out : Array (String × String) := #[]
  for line in splitNonEmptyLines txt do
    let [dig, rel] := line.splitOn "  " | return .error (inputMalformed a "inventory row")
    if !isHexLower64 dig || !canonical rel || out.any (·.1 == rel) then
      return .error (inputMalformed a "invalid or duplicate inventory path")
    out := out.push (rel, dig)
  if out.isEmpty then return .error (inputEmpty a "empty read-copy inventory")
  return .ok out

/-- Each moved file of the read copy, named with a content anchor (X09's `read_copy_changed`). -/
def compareReadCopy (inp : CoreIn) (expected current : Array (String × String)) : IO (Array Finding) := do
  let mut fs := #[]
  for (rel, dig) in expected do
    match current.find? (·.1 == rel) with
    | none => fs := fs.push (inputMissing (pathAnchor rel) "file in the captured read copy is absent")
    | some (_, actual) =>
      if actual != dig then
        let bytes ← try IO.FS.readBinFile (inp.tree / rel) catch _ => pure ByteArray.empty
        match String.fromUTF8? bytes with
        | some text => fs := fs.push (finding "read_copy_changed" [pathAnchor rel, hashAnchor text])
        | none => fs := fs.push (finding "read_copy_changed" [pathAnchor rel, "binary"])
  for (rel, _) in current do
    if !(expected.any (·.1 == rel)) then fs := fs.push (finding "read_copy_changed" [pathAnchor rel, "added"])
  return fs

structure GateReader where
  file : String
  sha : String
  family : String
  receipt : String
  deriving Inhabited

/-- The whole-book families: A-77's reviewed table (`policy/READERS.toml`, `[[role]] name`), data, never code
    (the reads contract 2.8 and its rulings: claude, astra, neon). At least three, each once. -/
def wholeBookFamilies (inp : CoreIn) : IO (Except Finding (Array String)) := do
  let a := "policy/READERS.toml"
  let txt ← match ← readPolicy inp "READERS.toml" with
    | .error e => return .error e
    | .ok t => pure t
  let result : Except Finding (Array String) := do
    let doc ← toml a txt
    let rows ← arr a doc "role"
    let mut names := #[]
    for r in rows do
      let n ← str a r "name"
      if !n.toList.all (fun c => ('a' ≤ c && c ≤ 'z') || c.isDigit || c == '-') then throw (inputMalformed a "family name")
      names := names.push n
    if names.size < 3 || !unique names then throw (inputMalformed a "at least three whole-book families, each once")
    return names
  return result

/-- The completed unit clearance (`reads/units/CLEARANCE.toml`, A-59's fields, the reads contract 2.7): its read-copy
    policy pin. -/
def clearancePin (inp : CoreIn) : IO (Except Finding String) := do
  let a := "evidence/reads/units/CLEARANCE.toml"
  let txt ← match ← readEvidence inp "reads/units/CLEARANCE.toml" with
    | .error e => return .error e
    | .ok t => pure t
  let bad := inputMalformed a "invalid clearance fields, time or full digests"
  let some v := (parseTomlStr txt).toOption | return .error bad
  let some time := valFieldStr? v "completed_at" | return .error bad
  if (parseRfc3339 time).isNone then return .error bad
  for k in #["units", "clear"] do
    let some (.int n) := valField? v k | return .error bad
    if n < 0 then return .error bad
  let digests := #["tree_sha256", "reads_sha256", "v1_sha256", "read_copy_policy_sha256"].map (valFieldStr? v ·)
  if !digests.all (fun d => d.any isHexLower64) then return .error bad
  return .ok ((valFieldStr? v "read_copy_policy_sha256").getD "")

/-- The single v1 selection loader. The whole-book manifest's gate readers, the gate rows of `reads/book/LAUNCH.tsv`
    (A-59's columns, the reads contract 2.7) and the reports at `reads/book/<family>.md` must name exactly the table's
    families, the same report bytes and the same read copy. No fixture bypass. -/
def loadV1Reads (inp : CoreIn) (readSha policySha : String) (manifest : Base.Value) : IO (Except Finding (Array GateReader)) := do
  let result : ExceptT Finding IO (Array GateReader) := do
    let ma := "evidence/wholebook/I/MANIFEST.toml"
    let la := "evidence/reads/book/LAUNCH.tsv"
    let mismatch := finding "read_manifest_mismatch" [ma]
    let families ← ExceptT.mk (wholeBookFamilies inp)
    let clearPin ← ExceptT.mk (clearancePin inp)
    if clearPin != policySha then throw (finding "read_copy_policy_changed" ["evidence/reads/units/CLEARANCE.toml"])
    let launchesText ← ExceptT.mk (readEvidence inp "reads/book/LAUNCH.tsv")
    let launchLines := splitNonEmptyLines launchesText
    let header := "reader\tjob\trole\tgate\tlaunched_at\ttree_sha256\tread_set_digest\tread_copy_policy_sha256"
    if launchLines[0]? != some header then throw (inputMalformed la "launch header")
    let mut launches := #[]
    for line in launchLines.extract 1 launchLines.size do
      let cols := (line.splitOn "\t").toArray
      if cols.size != 8 || cols.any (·.isEmpty) || !#["yes", "no"].contains cols[3]! ||
          (parseRfc3339 cols[4]!).isNone || !#[cols[5]!, cols[6]!, cols[7]!].all isHexLower64 then
        throw (inputMalformed la "launch row")
      launches := launches.push cols
    let gateLaunches := launches.filter (fun r => r[3]! == "yes")
    let rows ← arr ma manifest "reader"
    let gates := rows.filter (fun r => valFieldStr? r "kind" == some "gate")
    if gates.size != families.size || gateLaunches.size != families.size then throw mismatch
    let mut readers := #[]
    for fam in families do
      let fromManifest := gates.filter (fun r => valFieldStr? r "family" == some fam)
      let fromLaunch := gateLaunches.filter (fun r => r[0]! == fam)
      if fromManifest.size != 1 || fromLaunch.size != 1 then throw mismatch
      let row := fromManifest[0]!
      let l := fromLaunch[0]!
      let file ← str ma row "file"
      let sha ← str ma row "report_sha256"
      let role ← str ma row "role"
      let receipt := (valFieldStr? row "receipt").getD ""
      if !isHexLower64 sha then throw (inputMalformed ma "reader digest")
      if file != "reads/book/" ++ fam ++ ".md" || role != fam || l[2]! != fam || l[5]! != readSha then throw mismatch
      if l[7]! != policySha then throw (finding "read_copy_policy_changed" [la])
      let report ← ExceptT.mk (readEvidence inp file)
      if Base.Sha256.digest report.toUTF8 != sha then throw mismatch
      -- The report names its own family and the anonymous read copy (v1 score's final ```json block).
      let fragments := report.splitOn "```json"
      let fenced := fragments.length > 1
      let tailParts := (fragments.getLast!).splitOn "```"
      if fenced && tailParts.length < 2 then throw (inputMalformed (pathAnchor ("evidence/" ++ file)) "unclosed report JSON block")
      let reportJson := if fenced then tailParts.headD "" else report
      let some parsed := (parseJsonStr reportJson).toOption
        | throw (inputMalformed (pathAnchor ("evidence/" ++ file)) "malformed report JSON")
      let treeLines := (report.splitOn "\n").filter (fun l => (trimStr l).startsWith "tree=")
      if treeLines.any (fun l => trimStr l != "tree=" ++ readSha) then throw mismatch
      if valFieldStr? parsed "family" != some fam || valFieldStr? parsed "tree_sha256" != some readSha then throw mismatch
      let isComplete := match valField? parsed "complete" with | some (.bool true) => true | _ => false
      if valFieldStr? parsed "role" != some fam || valFieldStr? parsed "kind" != some "gate" || !isComplete then throw mismatch
      if valFieldStr? parsed "read_copy_policy_sha256" != some policySha then
        throw (finding "read_copy_policy_changed" [pathAnchor ("evidence/" ++ file)])
      let receiptParts := receipt.splitOn "@"
      if receiptParts.length != 2 || !canonical receiptParts[0]! || !isHexLower64 receiptParts[1]! then
        throw (finding "receipt_missing" [pathAnchor ("evidence/" ++ file)])
      let log ← ExceptT.mk (readEvidence inp receiptParts[0]!)
      if Base.Sha256.digest log.toUTF8 != receiptParts[1]! then throw (finding "receipt_missing" [pathAnchor ("evidence/" ++ file)])
      readers := readers.push {file, sha, family := fam, receipt}
    return readers
  result.run

private def candidates (s : String) : Bool :=
  let low := s.toLower
  let words := (norm low).splitOn " " |>.toArray |>.map fun w => String.ofList ((w.toList.dropWhile (!·.isAlphanum)).reverse.dropWhile (!·.isAlphanum)).reverse
  #["whole book", "whole-book", "the book as a whole", "every proposition of book", "all of book", "read as a whole"].any (containsSub low) ||
  #["i", "ii", "iii"].any (fun b => #["read", "reviewed", "covered", "checked"].any (fun verb => containsSub low ("book " ++ b ++ " is " ++ verb))) ||
  (containsSub low "all " && containsSub low "propositions proved in lean") ||
  (Id.run do
    for i in [:words.size] do
      if words[i]! == "read" && words[i+1]? == some "whole" then
        if (words.extract (i-10) (min words.size (i+12))).contains "book" then return true
    return false)

/-- An ATX heading line: up to three spaces, one to six `#`, then a blank or the line's end. `#1` or `#tag` is prose. -/
private def atxHeading (l : String) : Bool :=
  let rest := l.toList.dropWhile (· == ' ')
  let n := (rest.takeWhile (· == '#')).length
  l.length - rest.length ≤ 3 && 0 < n && n ≤ 6 && (rest.drop n).head?.all (fun c => c == ' ' || c == '\t')

private def sentences (txt : String) : Array String := Id.run do
  let mut out := #[]
  -- Paragraph boundaries and Markdown table rows are independent prose units; a neighbouring heading
  -- must never become part of a claim's identity. Wrapped prose inside a paragraph is whitespace-normalized.
  for para in (txt.replace "\r\n" "\n").splitOn "\n\n" do
    let proseUnits := if (para.splitOn "\n").any (fun l => (trimStr l).startsWith "|") then
      (para.splitOn "\n").toArray else #[para]
    for unitText in proseUnits do
      -- The headings that open a unit are not its prose; the prose under them, with no blank line between, is.
      -- What is left opens with prose, `#1` or `#tag` included, so a leading `#` no longer skips a unit.
      let text := norm (String.intercalate "\n" ((unitText.splitOn "\n").dropWhile (fun l => (trimStr l).isEmpty || atxHeading l)))
      if text.isEmpty then continue
      let parts := (text.splitOn ". ").toArray
      for i in [:parts.size] do
        let sentence := norm (parts[i]! ++ if i + 1 < parts.size then "." else "")
        if !sentence.isEmpty then out := out.push sentence
  return out

structure ClaimRow where
  file : String
  sha : String
  book : String
  kind : String
  deriving Inhabited

def core (inp : CoreIn) : IO CoreOut := do
  if inp.release != "v1" then return red (inputMalformed "--release" "A-69 is defined for Book I v1")
  let run : ExceptT Finding IO CoreOut := do
    let claimText ← ExceptT.mk (readPolicy inp "claims.toml")
    let doc ← toml "policy/claims.toml" claimText
    let rows ← arr "policy/claims.toml" doc "claim"
    let mut claims : Array ClaimRow := #[]
    for r in rows do
      let file ← str "policy/claims.toml" r "file"
      let sha ← str "policy/claims.toml" r "sentence_sha"
      let book ← str "policy/claims.toml" r "book"
      let kind ← str "policy/claims.toml" r "class"
      let _ ← str "policy/claims.toml" r "reviewer"
      let _ ← str "policy/claims.toml" r "ruling"
      if !canonical file || sha.length != 16 || !sha.toList.all V1.isHexLower || !#["I", "II", "III"].contains book || !#["whole_book", "not_claim"].contains kind then
        throw (inputMalformed "policy/claims.toml" "invalid claim row")
      if claims.any (fun c => c.file == file && c.sha == sha) then throw (inputMalformed "policy/claims.toml" "duplicate claim")
      claims := claims.push {file, sha, book, kind}
    -- The cut's pages: the tree files its include list selects (the installed checker's list in production).
    let (_, includeText, includeAnchor) ← ExceptT.mk (X06.readInclude inp)
    let rules ← match parseIncludeText includeText with
      | .error _ => throw (inputMalformed includeAnchor "invalid include list")
      | .ok r => pure r
    let skips := defaultSkipDirs ++ (if inp.fixtureMode then [".v1-inputs"] else [])
    let treeFiles ← ExceptT.mk (do
      try return .ok (← walkRegularFiles inp.tree skips [])
      catch _ => return .error (inputUnreadable "./" "cannot enumerate candidate tree"))
    let files := treeFiles.filter (includedBy rules)
    -- A public page the include list selects is read or fails closed: never skipped as absent or not a regular file.
    let pages := #["README.md", "RELEASE-NOTES.md", "book/I/index.md", "book/I/front.md", "CERTIFICATE.md", "AXIOMS.md"]
    -- The walk does not descend a symlinked folder, so a folder holding selected pages (`book`, `book/I`, `docs`,
    -- `docs/reports`) is refused as such a page is, never read as empty (S5 wave 2, A-69 F1).
    let treeEntries ← ExceptT.mk (do
      try return .ok (← walkTreeEntries inp.tree skips [])
      catch _ => return .error (inputUnreadable "./" "cannot enumerate candidate tree"))
    for (rel, kind) in treeEntries do
      if kind != .file then
        let pageHit := pages.any (fun p => includedBy rules p && (p == rel || p.startsWith (rel ++ "/")))
        let docsHit := (rel.startsWith "docs/" && rel.endsWith ".md" && includedBy rules rel) ||
          ((rel == "docs" || rel.startsWith "docs/") &&
            (includedBy rules (rel ++ "/a.md") || includedBy rules (rel ++ "/sub/a.md") ||
              rules.any (fun (pat, raw) => !pat.exclusion && raw.startsWith (rel ++ "/") && raw.endsWith ".md" &&
                includedBy rules raw)))
        if pageHit || docsHit then
          throw (inputUnreadable (pathAnchor rel) "nonregular public page or folder of public pages")
    for rel in pages do
      if includedBy rules rel && !files.contains rel then throw (inputMissing (pathAnchor rel) "public page absent")
    -- RELEASE-NOTES.md ships in the cut and describes the whole-book read: its claims are classed like the README's.
    let publicMd := files.filter fun f =>
      pages.contains f ||
      (f.startsWith "docs/" && f.endsWith ".md")
    let mut found : Array (String × String × String) := #[]
    let mut fs := #[]
    for file in publicMd do
      let txt ← ExceptT.mk (readTree inp file)
      for sentence in sentences txt do
        let sha := String.ofList ((Base.Sha256.digest sentence.toUTF8).toList.take 16)
        found := found.push (file, sha, sentence)
        if candidates sentence && !claims.any (fun c => c.file == file && c.sha == sha) then
          fs := fs.push (finding "unclassified" [pathAnchor file, hashAnchor sentence])
    for c in claims do
      if !found.any (fun (f, s, _) => c.file == f && c.sha == s) then
        fs := fs.push (finding "stale_class" [pathAnchor c.file, hashAnchor c.sha])
    let whole := claims.filter (·.kind == "whole_book")
    if whole.isEmpty then return CoreOut.ofFindings fs
    let policy ← ExceptT.mk (readCopyPolicy inp)
    let current ← ExceptT.mk (readCopyInventory inp policy)
    let readSha := inventorySha current
    let mut moved : Array Finding := #[]
    let mut checkedManifest := false
    for c in whole do
      let sentence := (found.find? (fun (f,s,_) => f == c.file && s == c.sha)).map (·.2.2) |>.getD c.sha
      let anchor := hashAnchor sentence
      if c.book != "I" then
        fs := fs.push (finding "no_whole_book_read" [c.book, anchor])
        continue
      let manifestText ← ExceptT.mk (readEvidence inp "wholebook/I/MANIFEST.toml")
      let ma := "evidence/wholebook/I/MANIFEST.toml"
      let manifest ← toml ma manifestText
      let treeSha ← str ma manifest "tree_sha256"
      if !isHexLower64 treeSha then throw (inputMalformed ma "tree digest")
      if treeSha != readSha then fs := fs.push (finding "stale_read" [anchor])
      let inventory ← strings ma manifest "inventory"
      if !unique inventory then throw (inputMalformed ma "duplicate inventory")
      let readerRows ← arr ma manifest "reader"
      if readerRows.isEmpty then
        fs := fs.push (finding "no_whole_book_read" [anchor])
        continue
      if !readerRows.any (fun r => valFieldStr? r "kind" == some "gate") then
        fs := fs.push (finding "trial_only" [anchor])
        continue
      let readers ← ExceptT.mk (loadV1Reads inp treeSha policy.sha manifest)
      if !checkedManifest then
        checkedManifest := true
        -- The captured read copy is the one the manifest names; the files that moved since are named one by one.
        let cap ← (ExceptT.lift (capturedInventory inp) : ExceptT Finding IO (Except Finding (Array (String × String))))
        match cap with
        | .error e => moved := moved.push e
        | .ok expected =>
          if inventorySha expected != treeSha then moved := moved.push (finding "read_manifest_mismatch" [ma])
          let changed ← (ExceptT.lift (compareReadCopy inp expected current) : ExceptT Finding IO (Array Finding))
          moved := moved ++ changed
      for unit in inp.units do
        if !inventory.contains unit.short then fs := fs.push (finding "partial_read" [unit.short])
      for extra in inventory do
        if !inp.units.any (·.short == extra) then throw (inputMalformed ma "inventory has unknown unit")
      -- Receipts must cover every owned file of every unit/companion named by the inventory.
      for reader in readers do
        let receiptPath := (reader.receipt.splitOn "@").headD ""
        let log ← ExceptT.mk (readEvidence inp receiptPath)
        for unit in inp.units do
          let unitFiles := inp.fileToNodes.toList.filterMap fun (file, nodes) =>
            if nodes.any (fun n => (n.splitOn ":").contains unit.short) then some file else none
          for file in (unitFiles ++ (inp.nodeFiles.getD "companions" #[]).toList).eraseDups do
            if !files.contains file then throw (inputMissing (pathAnchor file) "required unit/companion file absent from cut")
            let bytes ← ExceptT.mk (do
              try return .ok (← IO.FS.readBinFile (inp.tree / file))
              catch _ => return .error (inputUnreadable (pathAnchor file) "cannot read unit/companion file"))
            let binding := file ++ "@" ++ Base.Sha256.digest bytes
            if !(log.splitOn "\n").contains binding then fs := fs.push (finding "receipt_missing" [pathAnchor ("evidence/" ++ reader.file)])
    return CoreOut.ofFindings (fs ++ moved)
  match ← run.run with
  | .error e => return red e
  | .ok out => return out

def control : Control := {
  id := "A-69", family := "reads", scope := "book", control := "Public whole-book claims rest on the exact Book I gate reads",
  redWhen := "unclassified, stale, partial, substituted or trial-only whole-book evidence", upstream := "cut, inventory, read selection, policy", release := "v1"
  edges := #[{ id := "whole_book_claims", fromPats := #["index", "wholebook:I", "evidence", "policy", "checker", "certificate", "axioms-doc", "public-docs", "evaluation", "book:I", "foundations", "overlaps", "companions", "facts", "facts:u", "text:u", "proof:u", "record:u", "page:u", "commentary:u", "figures:u"], toPat := "release:v1", check := "whole_book_claims", status := .built, order := 1230 }]
  routes := #[{ check := "whole_book_claims", clean := "testdata/chain/A-69/clean", plant := "testdata/chain/A-69/plant-unclassified", target := "release:v1", key := "unclassified:README.md:hfff92f6f523b" }]
  plants := #[
    { check := "whole_book_claims", fixture := "testdata/chain/A-69/plant-input-unreadable", target := "release:v1", key := "input_unreadable:policy/claims.toml" },
    { check := "whole_book_claims", fixture := "testdata/chain/A-69/plant-partial", target := "release:v1", key := "partial_read:I.1" },
    { check := "whole_book_claims", fixture := "testdata/chain/A-69/plant-stale", target := "release:v1", key := "stale_read:h09fe72972446" },
    { check := "whole_book_claims", fixture := "testdata/chain/A-69/plant-other-book", target := "release:v1", key := "no_whole_book_read:II:h94c74c146f64" },
    { check := "whole_book_claims", fixture := "testdata/chain/A-69/plant-manifest-substitution", target := "release:v1", key := "read_manifest_mismatch:evidence/wholebook/I/MANIFEST.toml" },
    { check := "whole_book_claims", fixture := "testdata/chain/A-69/plant-no-policy", target := "release:v1", key := "input_missing:policy/READ-COPY.toml" },
    { check := "whole_book_claims", fixture := "testdata/chain/A-69/plant-pin-changed", target := "release:v1", key := "read_copy_policy_changed:evidence/reads/units/CLEARANCE.toml" },
    { check := "whole_book_claims", fixture := "testdata/chain/A-69/plant-policy-reordered", target := "release:v1", key := "partial_read:I.1" }
  ]
  inputs := #["README.md", "RELEASE-NOTES.md", "book/I/index.md", "book/I/front.md", "CERTIFICATE.md", "AXIOMS.md", "docs/*.md", "docs/reports/*.md", "--checker:book-I-include.txt", "v1/book-I-include.txt", "units/units.json", "every file of the read copy (the tree less v1/)", "--policy:claims.toml", "--policy:READ-COPY.toml", "--policy:READERS.toml", "--evidence:wholebook/I", "--evidence:reads/READ-SET-book-I.txt", "--evidence:reads/book", "--evidence:reads/units/CLEARANCE.toml", "--release"]
  -- The read copy binds every byte of these pages, so a moved byte is a named comparison (`read_copy_changed`), never
  -- a position: the harness proves prefix, suffix and removal of each instead of the blank-line insertion.
  compared := #["README.md", "RELEASE-NOTES.md", "book/I/index.md", "book/I/front.md", "CERTIFICATE.md", "AXIOMS.md"].map
    (fun i => ({ check := "whole_book_claims", input := i } : ComparedInput))
  causes := #["unclassified", "stale_class", "no_whole_book_read", "stale_read", "partial_read", "trial_only", "receipt_missing", "readers", "read_manifest_mismatch", "read_copy_policy_changed", "read_copy_undefined", "read_copy_changed"]
  cores := #[("whole_book_claims", .global core)]
}
end V1.Controls.A69

/-! ## Adapter -/
