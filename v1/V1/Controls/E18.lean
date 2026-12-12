import V1.Controls.A59
import Verify.Pattern
-- bz begin
import V1.Controls.E19
-- bz end

namespace V1.Controls.E18
open V1 V1.Chain V1.Controls V1.Controls.A76

structure ExceptionRow where
  unit : String
  key : String
  fromSha : String
  toSha : String
  ruling : String
  expires : Instant
  deriving Inhabited

/-- Input-level exact exception validation; no downstream read-node verdict is consulted. -/
def loadExceptions (inp : CoreIn) : IO (Except Finding (AuthorityTable × Array ExceptionRow)) := do
  let auth ← match ← inp.authority with | .error f => return .error f | .ok a => pure a
  let doc ← match ← policyToml inp "READ-EXCEPTIONS.toml" with | .error f => return .error f | .ok d => pure d
  let bad := inputMalformed "policy/READ-EXCEPTIONS.toml" "invalid exact retained-unit exception"
  let some fields := valDict? doc | return .error bad
  if fields.any (fun p => p.1 != "exception") then return .error bad
  let rows ← match valField? doc "exception" with
    | none => pure #[]
    | some v => match valList? v with | none => return .error bad | some r => pure r
  let mut out := #[]
  let mut seen : Array String := #[]
  for r in rows do
    let some fields := valDict? r | return .error bad
    if fields.any (fun p => !(#["unit", "key", "from_sha256", "to_sha256", "ruling", "expires_at"].contains p.1)) then return .error bad
    let some unit := valFieldStr? r "unit" | return .error bad
    let some key := valFieldStr? r "key" | return .error bad
    let some fromSha := valFieldStr? r "from_sha256" | return .error bad
    let some toSha := valFieldStr? r "to_sha256" | return .error bad
    let some ruling := valFieldStr? r "ruling" | return .error bad
    let some expiry := valFieldStr? r "expires_at" | return .error bad
    let some expires := parseRfc3339 expiry | return .error bad
    let keyParts := key.splitOn ":"
    if keyParts.length < 2 || !isCauseName (keyParts.headD "") || keyParts.any String.isEmpty ||
        (key.startsWith "file:" && !canonicalRel (String.ofList (key.toList.drop 5))) then return .error bad
    if !isUnitId unit || key.isEmpty || !isHexLower64 fromSha || !isHexLower64 toSha || fromSha == toSha ||
        ruling.isEmpty || seen.contains (unit ++ ":" ++ key) then return .error bad
    seen := seen.push (unit ++ ":" ++ key)
    out := out.push { unit, key, fromSha, toSha, ruling, expires }
  return .ok (auth, out)

def exactException (auth : AuthorityTable) (rows : Array ExceptionRow) (unit path oldSha newSha : String) : Bool := Id.run do
  let some now := auth.evalAt? | return false
  let key := "file:" ++ path
  let grant := s!"read-exception:{unit}:{key}:{oldSha}:{newSha}"
  let eligible := auth.grants grant
  return rows.any (fun r => r.unit == unit && r.key == key && r.fromSha == oldSha && r.toSha == newSha &&
    !r.expires.le now && eligible.contains r.ruling)

structure Exclusion where
  path : String
  folders : Array String
  ruling : String
  deriving Inhabited

def loadExclusions (inp : CoreIn) : IO (Except Finding (Array Exclusion)) := do
  let doc ← match ← policyToml inp "READ-EXCLUSIONS.toml" with | .error f => return .error f | .ok d => pure d
  let bad := inputMalformed "policy/READ-EXCLUSIONS.toml" "invalid declared exclusion"
  let some fields := valDict? doc | return .error bad
  if fields.any (fun p => p.1 != "exclusion") then return .error bad
  let rs ← match valField? doc "exclusion" with
    | none => pure #[]
    | some v => match valList? v with | none => return .error bad | some r => pure r
  let mut out := #[]
  for r in rs do
    let some fields := valDict? r | return .error bad
    if fields.any (fun p => !(#["path", "folders", "reason", "ruling"].contains p.1)) then return .error bad
    let some path := valFieldStr? r "path" | return .error bad
    let some folders := valField? r "folders" >>= valList? | return .error bad
    let some reason := valFieldStr? r "reason" | return .error bad
    let some ruling := valFieldStr? r "ruling" | return .error bad
    let fs := folders.filterMap valStr?
    if !canonicalRel path || path.startsWith "!" || (trimStr reason).isEmpty || ruling.isEmpty || fs.isEmpty || fs.size != folders.size ||
        fs.any (fun f => f != "units" && f != "book-I") then return .error bad
    out := out.push { path, folders := fs, ruling }
  return .ok out

/-- Public link tokenizer plus root-relative path tokens, including tokens inside code or quotations. -/
def namedPathsSplit (source txt : String) : Except Finding (Array String × Array String) := do
  let mut out := #[]
  let mut toks := #[]
  -- Ruled 24 Nov 17:3x (E18.md:66, "a Markdown or HTML link"): links are parsed by file type, in Markdown and
  -- HTML and in Lean comments only (a TOML binder string or Lean code is not Markdown); path tokens are read from
  -- Lean comments, not code, and from every other text.
  let commentText ← if source.endsWith ".lean" then do
      let scanned ← (Fidelity.scan txt).mapError (fun _ => inputMalformed (fileAnchor source) "cannot scan Lean comments")
      let chars := txt.toList.toArray
      pure (String.intercalate "\n" (scanned.comments.toList.map fun (i, j) => String.ofList (chars.extract i j).toList))
    else pure txt
  let linkText := if source.endsWith ".lean" || source.endsWith ".md" || source.endsWith ".html" || source.endsWith ".htm"
    then commentText else ""
  let mut targets : Array String := #[]
  for (_, token) in Links.docTokens linkText do
    let raw ← match token with
      | .plain t => pure t
      | .html t => (Links.htmlUnescape t).mapError (fun _ => inputMalformed (fileAnchor source) "invalid HTML link escape")
    if !Links.included raw then continue
    let (path, _) := Links.splitTarget raw
    if path.isEmpty then continue
    targets := targets.push path
    let mut depth := if path.startsWith "/" then 0 else (source.splitOn "/").length - 1
    for part in path.splitOn "/" do
      if part == ".." then
        if depth == 0 then throw (inputMalformed (fileAnchor source) "link escapes the candidate root")
        depth := depth - 1
      else if part != "." && !part.isEmpty then depth := depth + 1
    let resolved := Links.targetPath "/" ("/" ++ source) path
    let rel := String.ofList (resolved.toList.drop 1)
    -- A root file such as LICENSE is a path; its key anchor is `./LICENSE` (fileAnchor), never a refusal.
    if !canonicalRel rel then
      throw (inputMalformed (fileAnchor source) "noncanonical relative link target")
    if !out.contains rel then out := out.push rel
  let allowed := fun c : Char => c.isAlphanum || c == '/' || c == '.' || c == '_' || c == '-'
  let words := commentText.splitOn "\n" |>.flatMap (fun l => l.splitOn " ")
  for word in words do
    -- Split all punctuation except path punctuation; URLs are explicitly discarded first.
    if containsSub word "://" then continue
    let chars := word.toList.toArray
    let mut url := false
    for i in [:chars.size] do
      if i == 0 || #[ '"', '\'', '`', '(', '[', '<', '=' ].contains chars[i - 1]! then
        if !Links.included (String.ofList (chars.extract i chars.size).toList) then url := true
    if url then continue
    let chunks := String.ofList (word.toList.map (fun c => if allowed c then c else ' '))
    for raw in chunks.splitOn " " do
      let p := String.ofList (raw.toList.reverse.dropWhile (· == '.') |>.reverse)
      if p.contains '/' && canonicalRel p &&
          #["md", "toml", "lean", "svg", "json", "tsv", "txt", "png"].any (fun e => p.endsWith ("." ++ e)) && !out.contains p &&
          -- A link's target was resolved against its file above; it is never read again as a root path.
          !targets.contains p && !toks.contains p then
        toks := toks.push p
  return (out, toks)

/-- Link targets (resolved against their file) and path tokens, together. -/
def namedPaths (source txt : String) : Except Finding (Array String) :=
  (namedPathsSplit source txt).map fun (ls, ts) => ls ++ ts.filter (!ls.contains ·)

private def owned (inp : CoreIn) (u : BookIUnit) : Array String := Id.run do
  -- CoreIn's producer already resolves charter globs and unit views. Literal missing paths
  -- are retained too, so a missing source cannot disappear during the inventory walk.
  let raw := ((valField? u.json "charter" >>= fun c => valField? c "owns" >>= valList?).getD #[]).filterMap valStr?
  let mut out := raw.filter (fun p => !p.contains '*' && !p.startsWith "!")
  for kind in #["text", "proof", "record", "page", "commentary", "figures"] do
    for p in inp.nodeFiles.getD (kind ++ ":" ++ u.short) #[] do
      if !out.contains p then out := out.push p
  return out

private def addUnique (a : Array String) (p : String) : Array String := if a.contains p then a else a.push p

/-- Resolve standard library-independent import paths as well as explicit prose paths. -/
private def imports (txt : String) : Array String := Id.run do
  let mut out := #[]
  for line in txt.splitOn "\n" do
    let words := (trimStr line).splitOn " " |>.filter (!·.isEmpty)
    if words.head? == some "import" then
      for mod in words.drop 1 do
        if mod.startsWith "Elements." || mod.startsWith "Certificate." then
          out := addUnique out (mod.replace "." "/" ++ ".lean")
  return out

structure Closure where
  paths : Array String
  heath : Array String
  cited : Array String
  errors : Array Finding
  deriving Inhabited

private def moduleRelevant (path : String) (rs : Array (String × String)) : Bool :=
  path.endsWith ".lean" &&
    (!path.startsWith "Elements/BookII/" && !path.startsWith "Elements/BookIII/" ||
      rs.any (fun p =>
        (path.startsWith "Elements/BookII/" && containsSub p.1 ":Elements.BookII.") ||
        (path.startsWith "Elements/BookIII/" && containsSub p.1 ":Elements.BookIII.")))

private def existsEntry (p : System.FilePath) : IO Bool := do
  try let _ ← p.symlinkMetadata; return true catch _ => return false

/-- Figure sources cannot silently disappear from a fabricated read set. A-41 owns the other columns. -/
private def figurePages (inp : CoreIn) (u? : Option BookIUnit) : IO (Except Finding (Array String)) := do
  let rel := "figures/I/SOURCES.tsv"
  if !(← existsEntry (inp.tree / rel)) then return .ok #[]
  let txt ← match ← readText inp.tree rel rel with | .error f => return .error f | .ok t => pure t
  let ls := logicalLines txt
  let header := (ls[0]!.splitOn "\t").toArray
  let some unitCol := header.findIdx? (· == "unit") | return .error (inputMalformed rel "source table has no unit column")
  let some volCol := header.findIdx? (fun s => s == "volume" || s == "vol") | return .error (inputMalformed rel "source table has no volume column")
  let some pageCol := header.findIdx? (fun s => s == "page" || s == "pages") | return .error (inputMalformed rel "source table has no page column")
  let rows ← match table rel txt header with | .error f => return .error f | .ok r => pure r
  let mut pages := #[]
  for row in rows do
    if u?.any (·.short != row[unitCol]!) then continue
    let some v := row[volCol]!.toNat? | return .error (inputMalformed rel "invalid source volume")
    if v == 0 then return .error (inputMalformed rel "invalid source volume")
    for range in row[pageCol]!.splitOn "," do
      let bounds := (trimStr range).splitOn "-"
      let (lo, hi) ← match bounds with
        | [p] => match p.toNat? with | none => return .error (inputMalformed rel "invalid source page") | some n => pure (n, n)
        | [a, b] => match a.toNat?, b.toNat? with | some a, some b => pure (a, b) | _, _ => return .error (inputMalformed rel "invalid source page range")
        | _ => return .error (inputMalformed rel "invalid source page range")
      if lo == 0 || hi < lo || hi - lo > 500 then return .error (inputMalformed rel "invalid/bounded source page range")
      for p in [lo:hi + 1] do pages := addUnique pages s!"v{v}-p{pad3 p}"
  return .ok pages

private def heathLock (inp : CoreIn) (rs : Array (String × String)) (packet := false) : IO (Array Finding) := do
  -- CONTRACT-READS 2.4 and W02 change 9: a contract-layout unit folder's lock is the packet's
  -- `reads/heath-1908.lock`, required once the read set names a Heath page or scan.
  if packet && !(rs.any (fun p => p.1.startsWith "heath:" || p.1.startsWith "scan:")) then return #[]
  let selected : Option (System.FilePath × String × String) :=
    if packet then inp.evidence?.map (fun ev => (ev, "reads/heath-1908.lock", "evidence/reads/heath-1908.lock")) else none
  let outside := if packet then none else inp.heath.dir?.map (· / "heath-1908.lock")
  let selected ← if selected.isSome then pure selected else if let some p := outside then do
      if ← existsEntry p then pure (some (inp.heath.dir?.get!, "heath-1908.lock", "--heath/heath-1908.lock"))
      else pure none
    else pure none
  let selected ← if selected.isSome || packet then pure selected else do
    if ← existsEntry (inp.tree / "reads/heath-1908.lock") then
      pure (some (inp.tree, "reads/heath-1908.lock", "reads/heath-1908.lock"))
    else pure none
  let some (root, rel, anchor) := selected | return #[]
  let txt ← match ← readText root rel anchor with | .error f => return #[f] | .ok t => pure t
  let mut entries : Array (String × String) := #[]
  for raw in logicalLines txt do
    let line := trimStr raw
    if line.isEmpty || line.startsWith "#" then continue
    match line.splitOn "  " with
    | [sha, key] =>
      if !isHexLower64 sha || key.isEmpty || entries.any (·.1 == key) then
        return #[inputMalformed anchor "invalid/duplicate lock key or digest"]
      entries := entries.push (key, sha)
    | _ => return #[inputMalformed anchor "invalid Heath lock row"]
  if entries.isEmpty then return #[inputEmpty anchor "Heath lock has no entries"]
  let mut fs := #[]
  for (key, sha) in rs do
    if key.startsWith "heath:" || key.startsWith "scan:" then
      if (entries.find? (·.1 == key)).map (·.2) != some sha then
        fs := fs.push (inputMalformed anchor "read-set page/scan differs from locked source")
  return fs

/-- Declaration keys conservatively include shipped Book I/support modules, then follow imports.
    Book II/III modules enter only through an explicit reference or import. The exact graph lookup
    in Reads.lean is private (module request); this never executes the candidate. -/
-- bz begin
def closure (inp : CoreIn) (u? : Option BookIUnit) (rs : Array (String × String)) (packetLayout := false)
    (ownKeys? : Option (Array (String × String)) := none) (bound : Array String := #[])
    (graph : Std.HashMap String GraphNode := {}) : IO Closure := do
-- bz end
  -- The keys of the read set itself (not the module and manifest keys E18 adds to them) name the own texts.
  let ownKeys := ownKeys?.getD rs
  let mut paths := u?.map (owned inp) |>.getD #[]
  let mut errors : Array Finding := #[]
  let skips := defaultSkipDirs ++ (if inp.fixtureMode then [".v1-inputs"] else [])
  if u?.isNone then
    for u in inp.units do paths := paths ++ owned inp u
    paths := paths ++ #["README.md", "RELEASE-NOTES.md", "book/I/front.md", "book/I/index.md", "mishnah/intro/I.md"]
  -- Ruled 24 Nov 17:3x (E18.md:60, :74-75 against :154-155): the read's own texts are the start set (the unit's
  -- owned files, the paths its read set binds; for the book, every unit's and the book's own pages). A path they
  -- name must exist (`named_absent`); beyond them the fixpoint follows only paths that exist in the tree.
  let mut own := paths
  if u?.isNone then
    try
      for path in ← walkRegularFiles inp.tree skips checkerRootSkipDirs do
        paths := addUnique paths path
    catch _ => errors := errors.push (inputUnreadable "tree_paths" "cannot enumerate the whole-book read copy")
  let mut heath := #[]
  let mut cited := #[]
  let mut allModules := false
  for (key, _) in rs do
    let parts := key.splitOn ":"
    match parts with
    | [kind, path] =>
      if #["file", "record", "page"].contains kind then
        if canonicalRel path then
          paths := addUnique paths path
          if ownKeys.any (·.1 == key) then own := addUnique own path
        else errors := errors.push (inputMalformed "evidence/reads/" "noncanonical read-set file key")
      -- bz begin
      else if #["decl", "stmt", "axiom"].contains kind then
        if let some row := graph[path]? then paths := addUnique paths (row.module.replace "." "/" ++ ".lean")
        else if graph.isEmpty then allModules := true
        else errors := errors.push (inputMalformed "evidence/reads/" "read-set declaration missing from fresh graph")
      -- bz end
      else if kind == "heath" then heath := addUnique heath path
      else if kind == "cited" then cited := addUnique cited path
      else if kind == "overlap" then paths := addUnique paths "docs/reports/overlaps.md"; own := addUnique own "docs/reports/overlaps.md"
      else if kind == "term" then paths := addUnique paths "review/terms.toml"; own := addUnique own "review/terms.toml"
      else if key == "rubric:gate" then paths := addUnique paths "@rubric"
      else if !(#["facts", "scan"].contains kind) then
        errors := errors.push (inputMalformed "evidence/reads/" "unknown read-set key kind")
    | _ => errors := errors.push (inputMalformed "evidence/reads/" "malformed read-set key")
  match ← figurePages inp u? with
  | .error f => errors := errors.push f
  | .ok ps =>
    if !ps.isEmpty then paths := addUnique paths "figures/I/SOURCES.tsv"; own := addUnique own "figures/I/SOURCES.tsv"
    for page in ps do
      if !heath.contains page then
        errors := errors.push (inputMalformed "evidence/reads/" "figure source Heath page is absent from read set")
        heath := addUnique heath page
  -- bz begin
  if packetLayout || u?.isSome then
  -- bz end
    -- The reader takes cited statements from the folder's facts.json, which must be the tree's (change 8).
    if rs.any (fun p => p.1.startsWith "cited:" || p.1.startsWith "facts:") then
      paths := addUnique paths "facts.json"; own := addUnique own "facts.json"
  else if ← existsEntry (inp.tree / "reads/heath-1908.lock") then paths := addUnique paths "reads/heath-1908.lock"
  if allModules then
    try
      for rel in ← walkRegularFiles inp.tree skips checkerRootSkipDirs do
        if moduleRelevant rel rs then paths := addUnique paths rel
    catch _ => errors := errors.push (inputUnreadable "Elements/" "cannot enumerate declaration modules")
  let mut visited : Array String := #[]
  let mut treeFiles? : Option (Array String) := none
  let mut todo := paths
  while !todo.isEmpty do
    if visited.size > 20000 then
      errors := errors.push (inputMalformed "evidence/reads/" "closure exceeds 20000-file bound")
      break
    let path := todo.back!
    todo := todo.pop
    if visited.contains path || path == "@rubric" then continue
    if !canonicalRel path then
      errors := errors.push (inputMalformed "units/units.json" "noncanonical owned/named closure path")
      continue
    visited := visited.push path
    -- bz begin
    -- A unit reader judges only the declarations it uses in another file. Its prose
    -- and imports belong to that file's own reader (or to the shared Lean audit).
    if u?.any (fun u => notOwnedBy u path) then continue
    -- bz end
    match ← readBytes inp.tree path path with
    | .error f =>
      -- I1 step 50: the read error's input key stays beside named_absent (step 32 had dropped it, and with it the
      -- compared contract: removing a declared input such as book/I/01.md must give input_missing; i1f-g8s,
      -- E18 ABSENT). The route plant is now plant-stale, whose defect is no absence (see routes).
      errors := errors.push f
      if f.key.startsWith "input_missing:" then
        errors := errors.push { key := mkKey "named_absent" [fileAnchor path], msg := s!"required or named closure file absent from candidate ({f.msg})" }
    | .ok bytes =>
      if path.endsWith ".png" then continue
      let some text := String.fromUTF8? bytes
        | errors := errors.push (inputUnreadable (fileAnchor path) "invalid UTF-8 closure file"); continue
      let mut named : Array (String × Bool) := #[]
      match namedPathsSplit path text with
      | .error f => errors := errors.push f
      | .ok (ls, ts) => named := ls.map (·, false) ++ ts.map (·, true)
      let more := named ++ if path.endsWith ".lean" then (imports text).map (·, false) else #[]
      let fromOwn := own.contains path
      for (p0, isToken) in more do
        let mut p := p0
        if paths.contains p then continue
        let mut kind ← try pure (some (← (inp.tree / p).symlinkMetadata).type) catch _ => pure none
        -- E18.md:154, a prose token matched against existing tree paths: one written relative to its directory
        -- (`Tacit/Transfer.lean` for `Elements/Foundations/Tacit/Transfer.lean`) names the one tree file it ends.
        if kind.isNone && isToken && !bound.contains p then
          if treeFiles?.isNone then
            treeFiles? := some (← try walkRegularFiles inp.tree skips checkerRootSkipDirs catch _ => pure #[])
          let hits := (treeFiles?.getD #[]).filter (·.endsWith ("/" ++ p))
          if hits.size == 1 then
            p := hits[0]!
            kind := some .file
            if paths.contains p then continue
        -- A named directory is satisfied by the directory; a missing path counts when an own text names it, or when
        -- the folder's MANIFEST or E18's compared inputs bind it (then whoever names it).
        if kind == some .dir || (kind.isNone && !fromOwn && !bound.contains p) then continue
        paths := paths.push p
        todo := todo.push p
  return { paths, heath, cited, errors }

private def folderText (inp : CoreIn) (folder rel : String) (allowEmpty := false) : IO (Except Finding String) := do
  let some root := inp.evidence? | return .error (inputMissing "--evidence" "no evidence packet")
  let p := s!"reads/folders/{folder}/{rel}"
  readText root p ("evidence/" ++ p) allowEmpty

private def manifest (txt folder : String) : Except Finding (Array (String × String)) := do
  let anchor := s!"evidence/reads/folders/{folder}/MANIFEST.tsv"
  let rows ← table anchor txt #["path", "sha256"]
  let mut out := #[]
  for r in rows do
    if !canonicalRel r[0]! || !isHexLower64 r[1]! || out.any (·.1 == r[0]!) then
      throw (inputMalformed anchor "invalid/duplicate manifest path or digest")
    out := out.push (r[0]!, r[1]!)
  return out

-- bz begin
/-- Captured bytes use the same read forms as admission and emit. -/
def captureFormDigest (kind anchor : String) (bytes : ByteArray)
    (normalization : Array V1.Exclusion := semanticPageProjects) (proj : PageProjection := {})
    (unit : String := "") : Except Finding String := do
  if kind == "file" then return digest bytes
  let some txt := String.fromUTF8? bytes | throw (inputUnreadable anchor "invalid UTF-8 read form")
  if kind == "page" then return ← (pageFormDigest normalization proj unit bytes).mapError (inputMalformed anchor)
  if kind == "record" then return ← (recordTextForm normalization unit txt).mapError (inputMalformed anchor)
  throw (inputMalformed anchor "unknown captured read form")
-- bz end

/-- The retained folder is checked first, against its own frozen manifest and original file keys. -/
-- bz begin
private def capturedFiles (inp : CoreIn) (folder : String) (m rs : Array (String × String))
    (proj : PageProjection := {}) (normalization : Array V1.Exclusion := semanticPageProjects) : IO (Array Finding) := do
-- bz end
  let some root := inp.evidence? | return #[inputMissing "--evidence" "no evidence packet"]
  let repo := root / s!"reads/folders/{folder}/repo"
  let repoAnchor := s!"evidence/reads/folders/{folder}/repo"
  let kind ← try pure (← repo.symlinkMetadata).type catch _ => return #[inputMissing repoAnchor "missing captured repo"]
  if kind != .dir then return #[inputUnreadable repoAnchor "captured repo is a symlink/non-directory"]
  let mut fs := #[]
  try
    let entries ← walkTreeEntries repo [] [] true
    for (path, kind) in entries do
      if !canonicalRel path then
        fs := fs.push (inputMalformed repoAnchor "noncanonical captured entry")
        continue
      if kind != .file then
        fs := fs.push (inputUnreadable s!"evidence/reads/folders/{folder}/repo/{path}" "nonregular captured input")
      else if !m.any (·.1 == path) then
        fs := fs.push { key := mkKey "manifest" [fileAnchor path], msg := "unlisted file in captured repo" }
    for (path, sha) in m do
      match ← readBytes repo path s!"evidence/reads/folders/{folder}/repo/{path}" with
      | .error f =>
        fs := fs.push f
        fs := fs.push { key := mkKey "manifest" [fileAnchor path], msg := "manifest lists missing/unreadable file" }
      | .ok b =>
        if digest b != sha then fs := fs.push { key := mkKey "manifest" [fileAnchor path], msg := "captured bytes do not match original manifest" }
        for kind in #["file", "record", "page"] do
          if let some (_, expected) := rs.find? (·.1 == kind ++ ":" ++ path) then
            -- bz begin
            match captureFormDigest kind s!"evidence/reads/folders/{folder}/repo/{path}" b normalization proj folder with
            -- bz end
            | .error f => fs := fs.push f
            | .ok actual =>
              if expected != actual then fs := fs.push { key := mkKey "manifest" [fileAnchor path], msg := "captured bytes differ from the original read-set form digest" }
  catch _ => fs := fs.push (inputUnreadable s!"evidence/reads/folders/{folder}/repo" "cannot enumerate captured repo")
  return fs

private def heathPage? (key : String) : Option (Nat × Nat) := do
  let [v, p] := key.splitOn "-p" | none
  if !v.startsWith "v" then none else
    return (← (String.ofList (v.toList.drop 1)).toNat?, ← p.toNat?)

private def treeInputs : Array String := #["units/units.json", "book/I/NN.md", "review/I/NN.toml", "Elements/BookI/PropNN.lean",
  "Elements/Foundations/Axioms.lean", "Elements/Foundations/DefinitionsII.lean", "Elements/Companions.lean",
  "Elements.lean", "Audit.lean", "Audit/TiedRule.lean", "Certificate/ReleaseI.lean", "Certificate/Facts.lean",
  "heath/I/NN.md", "mishnah/I/NN.md", "reading/I/NN.md", "figures/I/NN.svg",
  "README.md", "RELEASE-NOTES.md", "book/I/front.md", "book/I/index.md", "mishnah/intro/I.md", "docs/reports/overlaps.md", "review/terms.toml", "facts.json"]

private def bookOnlyInputs : Array String := #["README.md", "RELEASE-NOTES.md", "mishnah/intro/I.md", "AXIOMS.md", "CERTIFICATE.md", "GRAPH.md", "lakefile.toml", "lean-toolchain", "Certificate/axioms.lock", "Certificate/release-i-binders.toml"]

/-- The files a folder binds by its MANIFEST (not the folder's own prompt, read-set copy and Heath pages) and the
    files E18 compares at this node: missing from the tree, each stays red whoever names it. -/
private def boundPaths (inp : CoreIn) (u? : Option BookIUnit) (m : Array (String × String)) : Array String :=
  let folderOnly := fun (p : String) => #["PROMPT.md", "READ-SET.txt", "MANIFEST.md", "GATE.md", "STATEMENTS.md"].contains p ||
    p.startsWith "heath-1908/" || p.startsWith "heath-pages/"
  let inputs := treeInputs.filter (fun i => u?.isNone || !bookOnlyInputs.contains i) ++ (if u?.isNone then bookOnlyInputs else #[])
  let units := match u? with | some u => #[u] | none => inp.units
  let compared := inputs.flatMap fun i => if containsSub i "NN" then units.map (fun u => i.replace "NN" (pad2 u.num)) else #[i]
  (m.map (·.1)).filter (!folderOnly ·) ++ compared

-- bz begin
private def checkFolder (inp : CoreIn) (u? : Option BookIUnit)
    (graph : Std.HashMap String GraphNode := {}) : IO CoreOut := do
  let normalization ← match ← E19.readNormalization inp with | .error e => return CoreOut.ofFindings #[e] | .ok e => pure e
-- bz end
  let folder := u?.map (·.short) |>.getD "book-I"
  let exceptionData ← match ← loadExceptions inp with
    | .error f => return CoreOut.ofFindings #[f]
    | .ok d => pure d
  let exclusions ← match ← loadExclusions inp with | .error f => return CoreOut.ofFindings #[f] | .ok e => pure e
  let readRel := u?.map (fun u => s!"reads/read-sets/{u.short}.txt") |>.getD "reads/READ-SET-book-I.txt"
  let rs ← match ← evidenceText inp readRel with
    | .error f => return CoreOut.ofFindings #[f]
    | .ok txt => match readSet ("evidence/" ++ readRel) txt with
      | .error f => return CoreOut.ofFindings #[f]
      | .ok rs => pure rs
  let m ← match ← folderText inp folder "MANIFEST.tsv" with
    | .error f => return CoreOut.ofFindings #[f]
    | .ok txt => match manifest txt folder with | .error f => return CoreOut.ofFindings #[f] | .ok m => pure m
  let withheldText ← match ← folderText inp folder "withheld.txt" true with
    | .error f => return CoreOut.ofFindings #[f]
    | .ok t => pure t
  let mut withheld : Array String := #[]
  for raw in withheldText.splitOn "\n" do
    let p := trimStr raw
    if p.isEmpty || p.startsWith "#" then continue
    if !canonicalRel p || withheld.contains p then
      return CoreOut.ofFindings #[inputMalformed s!"evidence/reads/folders/{folder}/withheld.txt" "invalid/duplicate withheld path"]
    withheld := withheld.push p
  let mut closureKeys := rs
  let mut ownKeys := rs
  -- bz begin
  if (u?.isNone || graph.isEmpty) && rs.any (fun p => #["decl:", "stmt:", "axiom:"].any (fun pre => p.1.startsWith pre)) then
  -- bz end
    for (path, sha) in m do
      if moduleRelevant path rs && !closureKeys.any (·.1 == "file:" ++ path) then
        closureKeys := closureKeys.push ("file:" ++ path, sha)
  if u?.isNone then
    for (path, sha) in m do
      if path != "GATE.md" && path != "STATEMENTS.md" && !path.startsWith "heath-pages/" &&
          !closureKeys.any (·.1 == "file:" ++ path) then
        closureKeys := closureKeys.push ("file:" ++ path, sha)
  if u?.isNone then
    for u in inp.units do
      let rel := s!"reads/read-sets/{u.short}.txt"
      let unitSet ← match ← evidenceText inp rel with
        | .error f => return CoreOut.ofFindings #[f]
        | .ok txt => match readSet ("evidence/" ++ rel) txt with
          | .error f => return CoreOut.ofFindings #[f]
          | .ok s => pure s
      for row in unitSet do
        if !closureKeys.any (·.1 == row.1) then closureKeys := closureKeys.push row
        if !ownKeys.any (·.1 == row.1) then ownKeys := ownKeys.push row
  let some root := inp.evidence? | return CoreOut.ofFindings #[inputMissing "--evidence" "no evidence packet"]
  let repo := root / s!"reads/folders/{folder}/repo"
  -- CONTRACT-READS 2.4 (ruled 24 Nov 17:07): a unit folder as make_folders.sh writes it carries the rubric in
  -- repo/PROMPT.md, Heath in repo/heath-1908/ and statements in repo/facts.json. The old fixture layout
  -- (GATE.md, STATEMENTS.md, heath-pages/) stays readable only until the fixtures are regenerated (ruling 5).
  let packetLayout ← if u?.isSome then do
      pure ((← existsEntry (repo / "PROMPT.md")) || (← existsEntry (repo / "heath-1908")))
    else pure false
  -- bz begin
  let c ← closure inp u? closureKeys packetLayout (some ownKeys) (boundPaths inp u? m) graph
  -- bz end
  -- bz begin
  let proj ← match u? with
    | some u => capturedPageProjection inp.tree repo u graph
    | none => pure ({} : PageProjection)
  let mut fs := c.errors ++ (← capturedFiles inp folder m rs proj normalization) ++ (← heathLock inp closureKeys packetLayout)
  -- bz end
  let policy? ← if u?.isNone then do
      match ← A59.readCopyPolicy inp with
      | .error f => return CoreOut.ofFindings (fs.push f)
      | .ok p => pure (some p)
    else pure none
  if let some p := policy? then
    -- Use the same complete transformation validator as A-59, including nonregular-path failures.
    match ← A59.readCopySha inp p with
    | .error f => return CoreOut.ofFindings (fs.push f)
    | .ok _ => pure ()
    let clearance ← match ← A59.loadClearance inp with | .error f => return CoreOut.ofFindings (fs.push f) | .ok c => pure c
    let launches ← match ← A59.loadLaunches inp with | .error f => return CoreOut.ofFindings (fs.push f) | .ok l => pure l
    let reports ← match ← A59.loadBookReports inp with | .error f => return CoreOut.ofFindings (fs.push f) | .ok r => pure r
    fs := fs ++ A59.readCopyPins p clearance launches
    if reports.size != 3 || (launches.filter (·.gate)).size != 3 then
      fs := fs.push (inputMalformed "evidence/reads/book/LAUNCH.tsv" "whole-book folder requires three score-selected gate reads")
    for r in reports do
      if (launches.filter (fun l => l.gate && l.reader == r.reader)).size != 1 then
        fs := fs.push (inputMalformed ("evidence/" ++ r.rel) "selected report lacks unique gate launch")
  for path in c.paths do
    if path == "@rubric" then continue
    let captured ← readBytes repo path s!"evidence/reads/folders/{folder}/repo/{path}"
    if withheld.contains path then
      let grant := s!"read-exclusion:{folder}:{path}"
      let authorized := exclusions.any (fun e => e.folders.contains (if u?.isSome then "units" else "book-I") &&
        (Verify.Pattern.parse e.path).matchesChars path.toList.toArray &&
        (exceptionData.1.grants grant).contains e.ruling)
      if !authorized then fs := fs.push { key := mkKey "exclusion_unauthorized" [fileAnchor path], msg := "withheld closure file has no exact active exclusion authority" }
      if captured.isOk || m.any (·.1 == path) then
        fs := fs.push { key := mkKey "manifest" [fileAnchor path], msg := "withheld path is also present in captured repo or manifest" }
    else
      match captured with
      | .error f =>
        fs := fs.push f
        fs := fs.push { key := mkKey "absent" [fileAnchor path], msg := "closure file absent from captured folder" }
      | .ok old =>
        if !m.any (·.1 == path) then fs := fs.push { key := mkKey "manifest" [fileAnchor path], msg := "closure file not in manifest" }
        match ← readBytes inp.tree path path with
        | .error _ => pure () -- closure already emitted the fail-closed and named_absent findings
        | .ok current =>
          let expected ← if path == "RELEASE-NOTES.md" then do
              if let some p := policy? then
                let some txt := String.fromUTF8? current | return CoreOut.ofFindings (fs.push (inputUnreadable (fileAnchor path) "invalid UTF-8"))
                match A59.anonymousText p txt with | .error f => return CoreOut.ofFindings (fs.push f) | .ok s => pure s.toUTF8
              else pure current
            else pure current
          -- bz begin
          let shared := u?.any (fun u => notOwnedBy u path)
          let normalized := u?.any fun u =>
            let kind := if path == s!"book/I/{pad2 u.num}.md" then "page" else if path == s!"review/I/{pad2 u.num}.toml" then "record" else ""
            if kind.isEmpty then false else
              let a := (captureFormDigest kind path old normalization proj u.short).toOption
              let b := (captureFormDigest kind path current normalization (pageProjection u graph) u.short).toOption
              a.isSome && a == b
          let projectedFacts ← if path == "facts.json" && u?.isSome then do
              let u := u?.get!
              let projection : ByteArray → Except String String := fun bytes => do
                let some txt := String.fromUTF8? bytes | Except.error "facts are not UTF-8"
                let json ← strictJson txt
                let m ← factsManifestProjection u (rs.map (fun (kv : String × String) => kv.1)) json
                let ps := m.toArray.map fun (k, v) => (Base.str k, Base.vs v)
                cjDigest (.dict ps)
              let oldForm := (projection old).toOption
              pure (oldForm.isSome && oldForm == (projection current).toOption)
            else pure false
          if !shared && !normalized && !projectedFacts && old != expected && !(u?.any (fun u => exactException exceptionData.1 exceptionData.2 u.short path (digest old) (digest current))) then
          -- bz end
            fs := fs.push { key := mkKey "stale" [fileAnchor path, "head"], msg := "captured file differs from expected read-copy bytes without exact active file exception" }
  if u?.isNone && (withheld.contains "README.md" || !(← isRegularFile (repo / "README.md"))) then
    fs := fs.push { key := "readme_absent", msg := "README.md must be in the whole-book read copy" }
  if c.paths.contains "@rubric" && packetLayout then
    -- Change 7: the rubric the reader was given is repo/PROMPT.md's body after the marker; its digest is the
    -- read set's rubric:gate (as `v1 reads` computes it from the gate file). No repo/GATE.md is required.
    let anchor := s!"evidence/reads/folders/{folder}/repo/PROMPT.md"
    let expected := ((rs.find? (·.1 == "rubric:gate")).map (·.2)).getD ""
    match ← readText repo "PROMPT.md" anchor with
    | .error f =>
      fs := fs.push f
      if f.key.startsWith "input_missing:" then
        fs := fs.push { key := mkKey "absent" [fileAnchor "PROMPT.md"], msg := "the unit prompt carrying the rubric is absent from the folder" }
    | .ok prompt =>
      let mark := "\n<!-- PROMPT BODY -->\n"
      match prompt.splitOn mark with
      | _ :: after :: rest =>
        if digest (String.intercalate mark (after :: rest)).toUTF8 != expected then
          fs := fs.push { key := mkKey "stale" [fileAnchor "PROMPT.md", "head"], msg := "the prompt's rubric body is not the read set's rubric:gate" }
      | _ => fs := fs.push (inputMalformed anchor "PROMPT.md has no prompt-body marker")
  else if c.paths.contains "@rubric" then
    let rubric ← match ← evidenceText inp "reads/GATE.md" with | .error f => return CoreOut.ofFindings (fs.push f) | .ok t => pure t
    let expected := ((rs.find? (·.1 == "rubric:gate")).map (·.2)).getD ""
    let body ← match rubric.splitOn "\n<!-- PROMPT BODY -->\n" with
      | [_, body] => if body.isEmpty then return CoreOut.ofFindings (fs.push (inputEmpty "evidence/reads/GATE.md" "empty rubric prompt body")) else pure body
      | _ => return CoreOut.ofFindings (fs.push (inputMalformed "evidence/reads/GATE.md" "rubric must identify one prompt body"))
    if digest body.toUTF8 != expected then fs := fs.push (inputMalformed "evidence/reads/GATE.md" "rubric prompt body differs from read set")
    match ← readBytes repo "GATE.md" s!"evidence/reads/folders/{folder}/repo/GATE.md" with
    | .error f => fs := fs.push f
    | .ok b => if b != rubric.toUTF8 then fs := fs.push { key := "stale:GATE.md:head", msg := "captured rubric bytes differ" }
  for key in c.heath do
    let some (v, pg) := heathPage? key
      | fs := fs.push (inputMalformed ("evidence/" ++ readRel) "invalid Heath page key"); continue
    let pageAnchor := s!"v{v}p{pg}"
    if packetLayout then
      -- Change 6: the page image and its OCR text sit under repo/heath-1908/, and the read set's heath: value is
      -- heath_lock.sh's form over the two folder files (the packet's lock binds that value to the store).
      let pngRel := s!"heath-1908/pages/vol{v}/p{pad3 pg}.png"
      let txtRel := s!"heath-1908/text/vol{v}/p{pad3 pg}.txt"
      let png ← readBytes repo pngRel s!"evidence/reads/folders/{folder}/repo/{pngRel}"
      let txt ← readBytes repo txtRel s!"evidence/reads/folders/{folder}/repo/{txtRel}"
      if let .error f := png then
        fs := fs.push f
        fs := fs.push { key := mkKey "page_image_absent" [pageAnchor], msg := "Heath page image missing from folder" }
      if let .error f := txt then
        fs := fs.push f
        fs := fs.push { key := mkKey "absent" [txtRel], msg := "Heath page text missing from folder" }
      match png, txt with
      | .ok p, .ok t =>
        -- bz begin
        let lockForm := heathPairDigest p t
        -- bz end
        if lockForm != ((closureKeys.find? (·.1 == "heath:" ++ key)).map (·.2)).getD "" then
          fs := fs.push { key := mkKey "stale" [pageAnchor], msg := "the folder's Heath page is not the one the read set binds" }
      | _, _ => pure ()
      continue
    let some heathRoot := inp.heath.dir?
      | fs := fs.push (inputMissing "--heath" "Heath OCR and page image sources required"); continue
    for ext in #["txt", "png"] do
      let source := s!"vol{v}/p{pad3 pg}.{ext}"
      let path := "heath-pages/" ++ source
      let original : Except Finding ByteArray ← do
        let fromFile ← readBytes heathRoot source ("--heath/" ++ source)
        match fromFile with
        | .error f =>
          if ext == "txt" && f.key.startsWith "input_missing:" then
            match ← readHeathPageText? inp.heath v pg with
            | some text =>
              if text.isEmpty then pure (.error (inputEmpty ("--heath/" ++ source) "empty OCR page"))
              else pure (.ok text.toUTF8)
            | none => pure (.error f)
          else pure (.error f)
        | .ok b => pure (.ok b)
      let captured ← readBytes repo path s!"evidence/reads/folders/{folder}/repo/{path}"
      match original with
      | .error f => fs := fs.push f
      | .ok b =>
        match captured with
        | .error f =>
          fs := fs.push f
          fs := fs.push { key := mkKey (if ext == "png" then "page_image_absent" else "absent") [if ext == "png" then pageAnchor else path], msg := "Heath page source missing from folder" }
        | .ok old =>
          if old != b then fs := fs.push { key := mkKey "stale" [fileAnchor path, "head"], msg := "Heath source differs from captured bytes" }
          if !m.any (·.1 == path) then fs := fs.push { key := mkKey "manifest" [fileAnchor path], msg := "Heath source unlisted in manifest" }
          if ext == "txt" then
            let expected := ((closureKeys.find? (·.1 == "heath:" ++ key)).map (·.2)).getD ""
            if expected != digest b then fs := fs.push (inputMalformed ("--heath/" ++ source) "OCR page source differs from the original read-set digest")
  let citedAnchor := fun (ref : String) => if ref == "E18" || u?.any (·.short == ref) then hashAnchor ref else identityAnchor ref
  if !c.cited.isEmpty && packetLayout then
    -- Change 8: a cited statement is read from repo/facts.json (its bytes are the tree's: facts.json is in the
    -- closure); its digest is the read set's cited: value, as `v1 reads` computes it.
    let anchor := s!"evidence/reads/folders/{folder}/repo/facts.json"
    match ← readText repo "facts.json" anchor with
    | .error f =>
      fs := fs.push f
      for ref in c.cited do
        fs := fs.push { key := mkKey "statement_missing" [citedAnchor ref], msg := "no facts.json in the folder" }
    | .ok txt =>
      match strictJson txt with
      | .error _ => fs := fs.push (inputMalformed anchor "invalid facts JSON")
      | .ok facts =>
        let props := (valField? facts "propositions" >>= valList?).getD #[]
        for ref in c.cited do
          let matching := props.filter (fun p => valFieldStr? p "ref" == some ref)
          let expected := ((rs.find? (·.1 == "cited:" ++ ref)).map (·.2)).getD ""
          let bound := match matching[0]?.bind (fun p => valFieldStr? p "statement") with
            | some st => (cjDigest (.dict #[(Base.str "statement", Base.vs st)])).toOption == some expected
            | none => false
          if matching.size != 1 || !bound then
            fs := fs.push { key := mkKey "statement_missing" [citedAnchor ref], msg := "cited ref's statement in the folder's facts.json is not the one the read set binds" }
  else if !c.cited.isEmpty then
    let statements ← match ← folderText inp folder "repo/STATEMENTS.md" with
      | .error f => fs := fs.push f; pure ""
      | .ok s => pure s
    let facts ← match ← readText inp.tree "facts.json" "facts.json" with
      | .error f => return CoreOut.ofFindings (fs.push f)
      | .ok txt => match strictJson txt with | .error _ => return CoreOut.ofFindings (fs.push (inputMalformed "facts.json" "invalid facts JSON")) | .ok v => pure v
    let some props := valField? facts "propositions" >>= valList?
      | return CoreOut.ofFindings (fs.push (inputMalformed "facts.json" "no proposition statements"))
    for ref in c.cited do
      let matching := props.filter (fun p => valFieldStr? p "ref" == some ref)
      let statement := matching[0]?.bind (fun p => valFieldStr? p "statement") |>.getD ""
      -- A line explicitly binds ref, a tab, and the exact statement; no substring collision.
      if matching.size != 1 || statement.isEmpty || !((statements.splitOn "\n").contains (ref ++ "\t" ++ statement)) then
        fs := fs.push { key := mkKey "statement_missing" [if ref == "E18" || u?.any (·.short == ref) then hashAnchor ref else identityAnchor ref], msg := "cited ref has no exact facts statement in STATEMENTS.md" }
  return CoreOut.ofFindings fs

def core (inp : CoreIn) (u : BookIUnit) : IO CoreOut := checkFolder inp (some u)
def bookCore (inp : CoreIn) : IO CoreOut := checkFolder inp none

-- bz begin
/-- R626.6 and BZ-2 part 1: a unit read binds a statement's kind and printed type, never its
    proof. The view's last column is the hash of the declaration's text form; for an `axiom:` or
    `stmt:` row R(u) does not bind that text (its proof), so it is compared only through the
    columns R(u) binds. A `decl:` row binds its text in R(u) and keeps all four columns. Any line
    not of the four-column form stays raw, so a malformed view still differs. -/
def boundUsedView (view : String) : String :=
  String.intercalate "\n" ((view.splitOn "\n").map fun line =>
    match line.splitOn "\t" with
    | [key, kind, ty, _] =>
      if key.startsWith "axiom:" || key.startsWith "stmt:" then s!"{key}\t{kind}\t{ty}\t" else line
    | _ => line)

def unitCore (inp : CoreIn) (f : E19.Facts) (u : BookIUnit) : IO CoreOut := do
  let _ ← match ← loadExceptions inp with | .error e => return CoreOut.ofFindings #[e] | .ok x => pure x
  let _ ← match ← loadExclusions inp with | .error e => return CoreOut.ofFindings #[e] | .ok x => pure x
  let (m, graph) ← match ← E19.currentUnitData inp f u false with
    | .error e => return e
    | .ok p => pure p
  let mut result ← checkFolder inp (some u) graph
  let rsText ← match ← readEvidence inp s!"reads/read-sets/{u.short}.txt" with
    | .error e => return result ++ CoreOut.ofFindings #[e]
    | .ok t => pure t
  let rs ← match E19.parseSet u.short rsText with
    | .error e => return result ++ CoreOut.ofFindings #[e]
    | .ok m => pure m
  let factKeys := (m.toArray.map (·.1) ++ rs.toArray.map (·.1)).filter fun k =>
    k.startsWith "facts:" || k.startsWith "cited:"
  if factKeys.any (fun k => m[k]? != rs[k]?) then
    result := result ++ CoreOut.ofFindings #[{ key := "stale:facts.json:head", msg := "captured facts projections differ from the current read binding" }]
  let text ← match ← leanUsedText inp.tree u m graph with
    | .error e => return result ++ CoreOut.ofFindings #[inputMalformed "LEAN-USED.txt" e]
    | .ok t => pure t
  let rel := s!"reads/folders/{u.short}/repo/LEAN-USED.txt"
  let some evidence := inp.evidence? | return result ++ CoreOut.ofFindings #[inputMissing "--evidence" "no packet"]
  let captured ← match ← readText evidence rel ("evidence/" ++ rel) text.isEmpty with
    | .error e => return result ++ CoreOut.ofFindings #[e]
    | .ok t => pure t
  if boundUsedView captured != boundUsedView text then
    return result ++ CoreOut.ofFindings #[{ key := "stale:LEAN-USED.txt:head", msg := "the shared Lean view differs from the current read binding" }]
  return result

-- bz end

def control : Control := {
  id := "E18", family := "edition", scope := "unit and book"
  control := "Every read folder contains its complete exact transitive source closure"
  redWhen := "a named source, captured file, image, statement or authorized exclusion is absent or stale"
  upstream := "candidate files, read sets, captured folders, policy, Heath sources", release := "v1"
  edges := #[{
    id := "readfolder_complete", fromPats := #["text:u", "proof:u", "record:u", "page:u", "commentary:u", "figures:u", "overlaps", "foundations", "companions", "facts", "facts:u", "index", "rubric", "evidence", "policy", "evaluation", "heath:u"],
    toPat := "readfolder:u", check := "readfolder_complete", status := .built, order := 500 }, {
    id := "readfolder_book_complete", fromPats := #["book:I", "readfolder:u", "evidence", "policy", "evaluation", "proof:u", "text:u", "record:u", "page:u", "commentary:u", "figures:u", "overlaps", "foundations", "facts", "facts:u", "index", "rubric", "certificate", "graph", "companions", "axioms-doc", "heath:u"],
    toPat := "readfolder:I", check := "readfolder_book_complete", status := .built, order := 510 }]
  routes := #[{
    check := "readfolder_complete", clean := "testdata/chain/E18/clean", plant := "testdata/chain/E18/plant-stale",
    target := "readfolder:I.1", key := "stale:book/I/01.md:head" }, {
    -- bz begin
    check := "readfolder_book_complete", clean := "testdata/chain/E18/clean-bz", plant := "testdata/chain/E18/plant-readme-removed",
    -- bz end
    target := "readfolder:I", key := "readme_absent" }]
  plants := (#[
    ("withheld", "exclusion_unauthorized:mishnah/I/01.md"), ("stale", "stale:book/I/01.md:head"),
    ("no-image", "page_image_absent:v1p242"), ("manifest", "manifest:book/I/01.md"),
    ("unlisted", "manifest:extra.txt"),
    ("missing-folder", "input_missing:evidence/reads/folders/I.1/MANIFEST.tsv"),
    ("empty-set", "input_empty:evidence/reads/read-sets/I.1.txt"),
    ("unreadable", "input_unreadable:evidence/reads/folders/I.1/MANIFEST.tsv"),
    ("authority-schema", "input_malformed:policy/AUTHORITY.toml"), ("no-at", "input_missing:--at"),
    ("carry-ungranted", "stale:mishnah/I/01.md:head"), ("carry-wrong", "stale:mishnah/I/01.md:head"),
    ("carry-expired", "stale:mishnah/I/01.md:head"), ("carry-retired", "stale:mishnah/I/01.md:head"),
    ("carry-future", "stale:mishnah/I/01.md:head"), ("carry-fraction", "stale:mishnah/I/01.md:head"),
    ("carry-tampered", "manifest:mishnah/I/01.md"), ("carry-extra-byte", "stale:mishnah/I/01.md:head"),
    ("exception-malformed", "input_malformed:policy/READ-EXCEPTIONS.toml"), ("reordered", "stale:book/I/01.md:head"),
    ("statement-only", "stale:mishnah/I/01.md:head"), ("decimal-anchor", "statement_missing:h548108961358"),
    ("no-evidence", "input_missing:--evidence"), ("no-policy", "input_missing:--policy"),
    ("carry-no-exception", "stale:mishnah/I/01.md:head"), ("carry-at-expiry", "stale:mishnah/I/01.md:head"),
    ("carry-from-wrong", "stale:mishnah/I/01.md:head"),
    ("lock-mismatch", "input_malformed:--heath/heath-1908.lock"), ("source-page-omitted", "input_malformed:evidence/reads/"),
    ("record-form", "manifest:review/I/01.toml"), ("page-form", "manifest:book/I/01.md"),
    ("root-anchor", "manifest:./I.1"), ("exception-key", "input_malformed:policy/READ-EXCEPTIONS.toml"),
    ("packet-path", "input_malformed:evidence/reads/folders/I.1/repo"),
    ("named-absent", "named_absent:docs/provenance/I.toml")
  ].map fun (name, key) => {
      check := "readfolder_complete", fixture := "testdata/chain/E18/plant-" ++ name,
      target := "readfolder:I.1", key }) ++ (#[
    ("policy-changed", "read_copy_policy_changed:clearance"), ("signed-folder", "stale:RELEASE-NOTES.md:head"),
    ("other-signoff-byte", "input_malformed:RELEASE-NOTES.md"),
    ("authority-schema", "input_malformed:policy/AUTHORITY.toml"), ("no-at", "input_missing:--at"),
    ("signoff-outside-span", "stale:RELEASE-NOTES.md:head"),
    ("pin-missing", "input_malformed:evidence/reads/units/CLEARANCE.toml"),
    ("launch-pin-missing", "input_malformed:evidence/reads/book/LAUNCH.tsv"),
    ("book-authority-future", "exclusion_unauthorized:reading/I/01.md"),
    ("book-authority-fraction", "exclusion_unauthorized:reading/I/01.md"),
    ("book-authority-retired", "exclusion_unauthorized:reading/I/01.md"),
    ("book-authority-schema", "input_malformed:policy/AUTHORITY.toml"),
    ("book-file-absent", "absent:lakefile.toml"), ("book-file-stale", "stale:AXIOMS.md:head")
  ].map fun (name, key) => {
      check := "readfolder_book_complete", fixture := "testdata/chain/E18/plant-" ++ name,
      target := "readfolder:I", key })
    -- bz begin
    ++ #[{ check := "readfolder_complete", fixture := "testdata/chain/BZ2/plant-used", target := "readfolder:I.1", key := "stale:LEAN-USED.txt:head" }]
    -- bz end
  inputs := treeInputs ++ bookOnlyInputs.filter (fun p => !treeInputs.contains p) ++ #["--evidence:reads/", "--policy:READ-EXCLUSIONS.toml", "--policy:READ-EXCEPTIONS.toml", "--policy:READ-COPY.toml", "--policy:AUTHORITY.toml", "--at", "--heath", "transitive named closure files"]
  -- bz begin
  compared := (#["readfolder_book_complete"].flatMap fun check =>
  -- bz end
    (treeInputs ++ bookOnlyInputs.filter (fun p => !treeInputs.contains p)).filter (fun p => isTreeTextInput p &&
      (check == "readfolder_book_complete" || !bookOnlyInputs.contains p))
      |>.map (fun input => { check, input }))
  -- bz begin
  causes := #["absent", "stale", "named_absent", "exclusion_unauthorized", "manifest", "statement_missing", "readme_absent", "page_image_absent", "read_copy_policy_changed", "manifest_failed"]
  -- bz end
  -- RELGATE U8: A-49 and C-147 are merged into E18's own registry row (merged_from), no registry rows of their own,
  -- so not folds: X10 refuses a claimed fold that is no registry row (fold_unbound).
  -- bz begin
  cores := #[("readfolder_book_complete", .global bookCore)]
  -- bz end
}
end V1.Controls.E18

/-! ## Adapter -/
-- Both file cores are bound by the frozen fileCoreAdapter, without a hand registration.
-- bz begin
namespace V1.Controls.E18
def checks : Array (String × V1.Chain.EdgeCheckFn) :=
  #[("readfolder_complete", leanUnitAdapter unitCore E19.facts)]
end V1.Controls.E18
-- bz end
