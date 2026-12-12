import V1.Controls.Core
import V1.Controls.Adapt
import V1.Controls.Shared.TreeInputs
import V1.Cut
import Links.Markdown
import Links.Paths
import V1.PublishAccepted

namespace V1.Controls.B22
open V1 V1.Chain V1.Controls

private def fail (key msg : String) : CoreOut := .ofFindings #[{key, msg}]

-- Hash before joining: a colon belongs to this identity, never to a new segment.
private def keyAnchor (raw : String) : String :=
  if raw.contains ':' || (anchorForm? raw).isNone then hashAnchor raw else raw

private def failAt (cause : String) (anchors : List String) (msg : String) : CoreOut :=
  fail (mkKey cause (anchors.map keyAnchor)) (String.intercalate ":" anchors ++ ": " ++ msg)
private def hash (s : String) (n : Nat := 16) : String := String.ofList ((Base.Sha256.digest s.toUTF8).toList.take n)
private def validPath (s : String) : Bool :=
  !s.isEmpty && !(System.FilePath.mk s).isAbsolute && !s.contains '\\' &&
  (s.splitOn "/").all (fun x => !x.isEmpty && x != "." && x != "..")
private def hex40 (s : String) : Bool := s.length == 40 && s.toList.all isHexLower

private def readInput (root : System.FilePath) (rel anchor : String) (emptyOK : Bool := false) : IO (Except Finding String) := do
  let context := anchor ++ ": "
  let anchor := keyAnchor anchor
  try
    let m ← (root / rel).symlinkMetadata
    if m.type != .file then return .error (inputUnreadable anchor (context ++ "expected a regular input file"))
  catch e =>
    match e with
    | .noFileOrDirectory .. => return .error (inputMissing anchor (context ++ "required input absent"))
    | _ => return .error (inputUnreadable anchor (context ++ "cannot inspect input"))
  match ← readUtf8File (root / rel) with
  | .error _ => return .error (inputUnreadable anchor (context ++ "cannot read UTF-8 input"))
  | .ok s =>
    if !emptyOK && (trimStr s).isEmpty then return .error (inputEmpty anchor (context ++ "empty input"))
    return .ok s

/-- review-b1 B22-01: the checker is the running installation (`IO.appPath`, `v1/.lake/build/bin/<exe>`), never the
    working directory: a tree judged from its own root holds `v1/` and `views/`, which must not judge it. -/
private def checkerDir : IO System.FilePath := do
  let p := (← IO.appPath).parent.get! / "../../.."
  if ← isRegularFile (p / "V1/Controls/Core.lean") then return ← IO.FS.realPath p
  throw (IO.userError "checker installation unavailable (run the installed v1 or v1-test executable)")

private def judgmentWork : IO System.FilePath := do
  let base := (← checkerDir) / ".control-work/B22/runs"
  IO.FS.createDirAll base
  for n in [:10000] do
    let p := base / s!"run-{n}"
    try
      IO.FS.createDir p
      return p
    catch _ => if !(← isPathDir p) then throw (IO.userError "cannot reserve publication workspace")
  throw (IO.userError "publication workspace exhausted")

private def strings (v : Base.Value) (key : String) : Option (Array String) :=
  valField? v key >>= valList? >>= (·.mapM valStr?)

structure Plan where
  commit : String
  parents : Array String
  tree : String
  publicFile : String
  deriving Inhabited

private def parsePlan (s : String) : Except String Plan := do
  let d ← parseTomlStr s
  let some commit := valFieldStr? d "commit" | throw "missing commit"
  let some parents := strings d "parents" | throw "missing parents"
  let some tree := valFieldStr? d "tree_sha256" | throw "missing tree_sha256"
  let some publicFile := valFieldStr? d "public_commits" | throw "missing public_commits"
  if !hex40 commit || !parents.all hex40 || parents.toList.eraseDups.length != parents.size || parents.contains commit then
    throw "invalid publish commit or parents"
  if !isHexLower64 tree || !validPath publicFile then throw "invalid tree digest or public-commit path"
  return {commit, parents, tree, publicFile}

private def repoName (s : String) : Bool :=
  match s.splitOn "/" with
  | [a,b] => !a.isEmpty && !b.isEmpty && (a ++ b).toList.all (fun c => c.isAlphanum || "-_.".contains c)
  | _ => false

structure Policy where
  privateRepos : Array String
  publicRepo : String
  include? : Option String
  deriving Inhabited

private def parsePolicy (s : String) : Except String Policy := do
  let d ← parseTomlStr s
  let some privateRepos := strings d "private_repos" | throw "missing private_repos"
  let some publicRepo := valFieldStr? d "public_repo" | throw "missing public_repo"
  if privateRepos.isEmpty || !privateRepos.all repoName || !repoName publicRepo then throw "invalid repository names"
  if privateRepos.any (fun r => r.toLower == publicRepo.toLower) then throw "public repository is listed private"
  let include? := valFieldStr? d "include"
  if (valField? d "include").isSome && include?.isNone then throw "include must be a string path"
  if let some f := include? then if !validPath f then throw "invalid include path"
  return {privateRepos, publicRepo, include?}

private def metadata (p : String) : Bool :=
  (p.splitOn "/").any fun x => #[".git", ".gitmodules", "packed-refs", "FETCH_HEAD", "ORIG_HEAD"].contains x

private def bundle (p : String) (b : ByteArray) : Bool :=
  #[".bundle", ".pack", ".idx"].any (fun ext => p.toLower.endsWith ext) ||
  #["# v2 git bundle", "# v3 git bundle", "PACK"].any (fun magic => b.extract 0 magic.toUTF8.size == magic.toUTF8)

/-- Decode before repository and path classification, including percent-encoded
    URL components and HTML numeric entities. -/
private def decode (s : String) : String := Id.run do
  let mut s := s.replace "&amp;" "&" |>.replace "&colon;" ":" |>.replace "&sol;" "/" |>.replace "&period;" "."
  for _ in [:3] do
    let a := s.toList.toArray
    let mut out := ""
    let mut i := 0
    while i < a.size do
      if a[i]! == '&' && a[i+1]? == some '#' then
        let mut j := i+2
        let isHex := a[j]? == some 'x' || a[j]? == some 'X'
        if isHex then j := j+1
        let start := j
        while j < a.size && a[j]! != ';' && j < start+8 do j := j+1
        if a[j]? == some ';' then
          let digits := String.ofList (a.extract start j).toList
          let n := if isHex then digits.toList.foldlM (fun v c => do
              let d ← if c.isDigit then some (c.toNat - '0'.toNat) else if c.toLower >= 'a' && c.toLower <= 'f' then some (10+c.toLower.toNat-'a'.toNat) else none
              return v*16+d) 0 else digits.toNat?
          if let some n := n then out := out.push (Char.ofNat n); i := j+1; continue
      out := out.push a[i]!
      i := i+1
    s := Links.percentDecode out
  return s

/-- The bare URL forms `extractLinkTargets` lists below (judgefix: split out of it unchanged, so the checker's own code
    is still read for them). -/
def bareLinkTargets (text : String) : Array String := Id.run do
  let mut out : Array String := #[]
  let a := text.toList.toArray
  let mut i := 0
  while i < a.size do
    let tail := String.ofList (a.extract i (min (i+26) a.size)).toList
    let tLow := tail.toLower
    if tLow.startsWith "https://" || tLow.startsWith "http://" || tLow.startsWith "ssh://" ||
        tLow.startsWith "git://" || tLow.startsWith "git@github.com:" ||
        tLow.startsWith "//github" || tLow.startsWith "//www.github" || tLow.startsWith "//raw.githubusercontent." then
      let mut j := i
      while j < a.size && !a[j]!.isWhitespace && !("<>\"'`()[]{}".contains a[j]!) do j := j+1
      let target := String.ofList (a.extract i j).toList
      out := out.push (String.ofList (target.toList.reverse.dropWhile (fun c => ".,;".contains c)).reverse)
      i := j
    -- review-b1 B22-02: GitHub (GFM) also autolinks a bare `www.` address; read it as the https URL it renders.
    else if tail.toLower.startsWith "www." && (i == 0 || !(a[i-1]!.isAlphanum || "/.@:_-".contains a[i-1]!)) then
      let mut j := i
      while j < a.size && !a[j]!.isWhitespace && !("<>\"'`()[]{}".contains a[j]!) do j := j+1
      let target := String.ofList (a.extract i j).toList
      out := out.push ("https://" ++ String.ofList (target.toList.reverse.dropWhile (fun c => ".,;".contains c)).reverse)
      i := j
    else i := i+1
  return out

/-- Markdown inline/reference destinations and HTML href/src use the shipped
    parser. Bare HTTP(S), `ssh://`, `git://` and `git@github.com:` URLs and protocol-relative `//github`,
    `//www.github` and `//raw.githubusercontent.` links (any letter case) are also scanned in every published text
    file, as are bare `www.` addresses (`bareLinkTargets`). -/
def extractLinkTargets (text : String) : Array String :=
  let doc := (Links.docTokens text).map fun (_, t) => match t with
    | .plain s => s | .html s => s
  (doc ++ bareLinkTargets text).foldl (fun acc s => if acc.contains s then acc else acc.push s) #[]

/-- judgefix (the owner's ruling of 3 Dec 2026, `V1.PublishAccepted.ruling`): the checker's own code. Only the checker's
    source and machine-config cut files under `v1/` (`.lean`, `.toml`, `.json`, `.sha256`, `v1/lean-toolchain`,
    `v1/book-I-include.txt`) are shown by GitHub as plain source/text where markdown and HTML link syntax is not a link
    a reader can follow: such a file is read for its bare URLs only (`bareLinkTargets`: `private_link`, `private_commit`
    still apply), not by the markdown parser. Every other cut file under `v1/` (including `.md`, `.markdown`, `.mkd`,
    `.mdown`, `.mdx`, `.html`, `.htm`, `.xhtml`, `.svg`, and any future document format) fails closed and is read by
    `extractLinkTargets` as before. -/
def checkerCode (path : String) : Bool :=
  path.startsWith "v1/" &&
    (path == "v1/lean-toolchain" || path == "v1/book-I-include.txt" ||
      #[".lean", ".toml", ".json", ".sha256"].any (fun e => path.toLower.endsWith e))

private def relativeTarget (source target : String) : Option String := Id.run do
  let (target, _) := Links.splitTarget target
  if target.isEmpty then return some source
  if target.contains '\\' || target.startsWith "/" then return none
  let mut parts := (source.splitOn "/").dropLast.toArray
  for part in target.splitOn "/" do
    if part == "." || part.isEmpty then continue
    if part == ".." then
      if parts.isEmpty then return none
      parts := parts.pop
    else parts := parts.push part
  return some (String.intercalate "/" parts.toList)

private def linkFindings (source raw : String) (policy : Policy) (plan : Plan) (publicIds paths : Array String) : Array Finding := Id.run do
  let target := decode (trimStr raw)
  let urlText := String.ofList (target.toList.filter fun c => c != '\t' && c != '\r' && c != '\n')
  let urlText := (((urlText.splitOn "#").headD "").splitOn "?").headD "" |>.replace "\\" "/"
  let lower := urlText.toLower
  if (lower.startsWith "https:" && !lower.startsWith "https://") || (lower.startsWith "http:" && !lower.startsWith "http://") then
    return #[{key := mkKey "input_malformed" [keyAnchor source], msg := source ++ ": " ++ raw ++ ": HTTP link has no explicit URL authority"}]
  let noScheme := if lower.startsWith "https://" then String.ofList (urlText.toList.drop 8)
    else if lower.startsWith "http://" then String.ofList (urlText.toList.drop 7)
    else if lower.startsWith "//" then String.ofList (urlText.toList.drop 2)
    else if lower.startsWith "ssh://" then String.ofList (urlText.toList.drop 6)
    else if lower.startsWith "git://" then String.ofList (urlText.toList.drop 6)
    else if lower.startsWith "git@github.com:" then "github.com/" ++ String.ofList (urlText.toList.drop 15) else ""
  if !noScheme.isEmpty then
    -- review b11 B-22-F2: `https:///github.com/...` still names github.com; extra slashes are no authority.
    let noScheme := String.ofList (noScheme.toList.dropWhile (· == '/'))
    let rawSegments := noScheme.splitOn "/"
    let mut normalized := #[rawSegments.headD ""]
    for segment in rawSegments.tail! do
      if segment.isEmpty || segment == "." then continue
      if segment == ".." then
        if normalized.size > 1 then normalized := normalized.pop
      else normalized := normalized.push segment
    let segments := normalized.toList
    let host := (((segments.headD "").splitOn "@").getLast?.getD "").toLower
    let host := (host.splitOn ":").headD ""
    let host := String.ofList (host.toList.reverse.dropWhile (· == '.')).reverse
    if host != "github.com" && host != "www.github.com" && host != "raw.githubusercontent.com" then return #[]
    let owner := segments.getD 1 ""
    let repo := (segments.getD 2 "").toLower
    let repo := if repo.endsWith ".git" then String.ofList (repo.toList.take (repo.length-4)) else repo
    let repoPath := owner.toLower ++ "/" ++ repo
    if policy.privateRepos.any (fun s => s.toLower == repoPath) then
      return #[{key := mkKey "private_link" [keyAnchor source, hashAnchor raw], msg := source ++ ": " ++ raw ++ ": link targets a private repository"}]
    if repoPath == policy.publicRepo.toLower then
      -- review b11 B-22-F2: GitHub routes are case-insensitive (`/Commit/<rev>`), and `/raw/<rev>/...`,
      -- `/blame/<rev>/...` and `/commits/<rev>` name a revision as `/commit/`, `/tree/` and `/blob/` do.
      let kind := (segments.getD 3 "").toLower
      let id := if host == "raw.githubusercontent.com" then segments.getD 3 "" else segments.getD 4 ""
      if host == "raw.githubusercontent.com" || #["commit", "tree", "blob", "raw", "blame", "commits"].contains kind then
        if id != plan.commit && !publicIds.contains id then
          return #[{key := mkKey "private_commit" [keyAnchor source, hashAnchor id], msg := source ++ ": " ++ raw ++ ": URL revision is not attested public or the publish commit"}]
      -- S5 wave 2, B-22 F2: `/compare/<rev>`, `/compare/<base>...<head>` and `/compare/<base>..<head>` name each
      -- revision too; every one is attested public or the publish commit.
      else if kind == "compare" then
        let spec := segments.getD 4 ""
        let revs := (if (spec.splitOn "...").length > 1 then spec.splitOn "..." else spec.splitOn "..").filter (!·.isEmpty)
        return (revs.filter (fun rev => rev != plan.commit && !publicIds.contains rev)).toArray.map fun rev =>
          {key := mkKey "private_commit" [keyAnchor source, hashAnchor rev], msg := source ++ ": " ++ raw ++ ": URL revision is not attested public or the publish commit"}
    return #[]
  if !Links.included target then return #[]
  match relativeTarget source target with
  -- judgefix: a link to a FOLDER of the cut (some cut file lies below it) names something the public repository
  -- holds, as a link to a file does; the cut root itself (an empty path) is not taken as a folder.
  | some p => if paths.contains p || (!p.isEmpty && paths.any (·.startsWith (p ++ "/"))) then return #[]
  | none => pure ()
  return #[{key := mkKey "private_path" [keyAnchor source, hashAnchor raw], msg := source ++ ": " ++ raw ++ ": relative link target is outside the cut manifest"}]

private def manifestPaths (s : String) : Except String (Array (String × String)) := do
  let rows := splitNonEmptyLines s
  if rows[0]? != some "path\tsha256" then throw "bad manifest header"
  let mut out := #[]
  for line in rows.extract 1 rows.size do
    match line.splitOn "\t" with
    | [p,h] =>
      if !validPath p || !isHexLower64 h || out.any (fun row => row.1 == p) then throw "invalid manifest row"
      out := out.push (p,h)
    | _ => throw "malformed manifest row"
  if out.isEmpty then throw "empty cut manifest"
  return out

/-- The run's workspace (`.control-work/B22/runs/run-<n>`: the cut and `BOUND.tsv`) lives for this run only: it is
    removed on every exit path, pass, fail, timeout or error, so runs never exhaust the 10,000 slots (S5 wave 2,
    B-22 F1). -/
private def runCore (inp : CoreIn) : IO CoreOut := do
  let workRef ← IO.mkRef (none : Option System.FilePath)
  try
    let some evidence := inp.evidence? | return fail "input_missing:--evidence" "publish evidence is required"
    let some policyRoot := inp.policy? | return fail "input_missing:--policy" "publication policy is required"
    let planTxt ← match ← readInput evidence "release/publish-plan.toml" "evidence/release/publish-plan.toml" with
      | .ok t => pure t | .error f => return .ofFindings #[f]
    let plan ← match parsePlan planTxt with
      | .ok p => pure p | .error e => return fail "input_malformed:evidence/release/publish-plan.toml" e
    let publicTxt ← match ← readInput evidence ("release/" ++ plan.publicFile) ("evidence/release/" ++ plan.publicFile) with
      | .ok t => pure t | .error f => return .ofFindings #[f]
    let publicIds := splitNonEmptyLines publicTxt
    if !publicIds.all hex40 || publicIds.toList.eraseDups.length != publicIds.size then
      return failAt "input_malformed" ["evidence/release/" ++ plan.publicFile] "invalid or duplicate public commit id"
    let policyTxt ← match ← readInput policyRoot "PUBLISH.toml" "policy/PUBLISH.toml" with
      | .ok t => pure t | .error f => return .ofFindings #[f]
    let policy ← match parsePolicy policyTxt with
      | .ok p => pure p | .error e => return fail "input_malformed:policy/PUBLISH.toml" e
    let v1 ← checkerDir
    -- ADAPT B-22 E-f: `include` is a fixture-only field; in production the cut is made with the checker's own list.
    if policy.include?.isSome && !inp.fixtureMode then
      return fail "input_malformed:policy/PUBLISH.toml" "include is allowed in fixture mode only; production cuts with v1/book-I-include.txt"
    let includeRoot := if policy.include?.isSome then policyRoot else v1
    let includeRel := policy.include?.getD "book-I-include.txt"
    let includeAnchor := if policy.include?.isSome then "policy/" ++ includeRel else "v1/book-I-include.txt"
    let inc ← match ← readInput includeRoot includeRel includeAnchor with
      | .ok t => pure t | .error f => return .ofFindings #[f]
    -- cutTree deliberately skips .git directories; refuse an explicit include
    -- before that skip can hide a forbidden path.
    for line in splitNonEmptyLines inc do
      if !line.startsWith "#" && !line.startsWith "!" && metadata line then
        return failAt "git_metadata" [line] "include requests repository metadata"
    let work ← judgmentWork
    workRef.set (some work)
    let cut := work / "cut"
    let treeAbs ← IO.FS.realPath inp.tree
    let includeAbs ← IO.FS.realPath (includeRoot / includeRel)
    let limit ← resolveStepTimeoutMs "cut" inp.timeoutMs? inp.stepTimeouts
    let r ← runProcTimed (v1 / ".lake/build/bin/v1").toString #["cut", treeAbs.toString, includeAbs.toString, cut.toString]
      (some v1) #[("LEAN_ABORT_ON_PANIC", some "1")] (some limit)
    if r.timedOut then return .ofTimeout "cut" "cut exceeded its limit"
    let verdicts := (splitNonEmptyLines r.stdout).filter (·.startsWith "v1 cut:")
    if r.exitCode != 0 || verdicts.size != 1 || !(verdicts[0]!.startsWith "v1 cut: PASS:") || (splitNonEmptyLines r.stdout).back? != verdicts.back? then
      return fail "cut_failed" "cut failed or did not print exactly one final PASS verdict"
    let manifest ← match ← readInput cut "MANIFEST.tsv" "MANIFEST.tsv" with
      | .ok t => pure t | .error f => return .ofFindings #[f]
    let rows ← match manifestPaths manifest with
      | .ok xs => pure xs | .error e => return fail "input_malformed:MANIFEST.tsv" e
    let paths := rows.map (·.1)
    let digest ← match ← treeSha256 cut with
      | .ok h => pure h | .error _ => return fail "input_unreadable:MANIFEST.tsv" "cannot digest cut"
    let mut fs : Array Finding := #[]
    -- judgefix: the links accepted by name (V1/PublishAccepted.lean, the owner's ruling) are data the checker holds: a list
    -- that fails its own check judges nothing.
    if let some why := PublishAccepted.lint then
      return failAt "input_malformed" ["checker/V1/PublishAccepted.lean"] why
    let mut accepted : Array PublishAccepted.Row := #[]
    if digest != plan.tree then fs := fs.push {key := "plan_unbound", msg := "publish plan tree_sha256 differs from the fresh cut"}
    for parent in plan.parents do
      if !publicIds.contains parent then fs := fs.push {key := mkKey "private_parent" [hashAnchor parent], msg := parent ++ ": publish commit has a parent not in the public inventory"}
    for (path,h) in rows do
      let bytes ← IO.FS.readBinFile (cut / path)
      if Base.Sha256.digest bytes != h then return fail "input_malformed:MANIFEST.tsv" "cut bytes disagree with manifest"
      if metadata path then fs := fs.push {key := mkKey "git_metadata" [keyAnchor path], msg := path ++ ": repository metadata in cut"}
      if bundle path bytes then fs := fs.push {key := mkKey "history_bundle" [keyAnchor path], msg := path ++ ": history archive in cut"}
      let textExt := #[".md", ".toml", ".lean", ".svg", ".html", ".htm", ".txt", ".cff", ".json"].any (fun ext => path.toLower.endsWith ext)
      let text? := String.fromUTF8? bytes
      if textExt && text?.isNone then return fail (mkKey "input_unreadable" [keyAnchor path]) (path ++ ": published text is not UTF-8")
      if let some text := text? then
        if textExt && text.contains (Char.ofNat 0) then return fail (mkKey "input_malformed" [keyAnchor path]) (path ++ ": NUL in a published text file")
        -- UTF-8 files without NUL are text regardless of their extension.
        if textExt || !text.contains (Char.ofNat 0) then
          for target in (if checkerCode path then bareLinkTargets text else extractLinkTargets text) do
            let lf := linkFindings path target policy plan publicIds paths
            -- judgefix: a link that is private_path and is a row of the owner's list, exactly (its file, its text,
            -- the path it names), is accepted by name and printed below; any other stays a finding.
            let row? := if lf.size == 1 && lf[0]!.key.startsWith "private_path:" then
                PublishAccepted.rows.find? fun r =>
                  r.source == path && r.link == target && relativeTarget path (decode (trimStr target)) == some r.target
              else none
            match row? with
            | some r => if !accepted.contains r then accepted := accepted.push r
            | none => fs := fs ++ lf
    -- judgefix: every row of the list must be used: a row whose link the judged cut no longer holds unresolved (gone
    -- from its file, or its target now in the cut) is stale and fails. A fixture is not the release tree: there a row
    -- whose file the cut does not hold is not judged; on a production cut every row is.
    for r in PublishAccepted.rows do
      if !accepted.contains r && (!inp.fixtureMode || paths.contains r.source) then
        let staleKey := mkKey "accepted_stale" [keyAnchor r.source, hashAnchor r.link]
        let staleMsg := r.source ++ ": " ++ r.link ++ ": accepted by name (" ++ PublishAccepted.ruling ++ ") but not a link the judged cut holds unresolved: the list is stale"
        fs := fs.push {key := staleKey, msg := staleMsg}
    for (root,rel,anchor,expected) in #[(evidence,"release/publish-plan.toml","evidence/release/publish-plan.toml",planTxt),(evidence,"release/" ++ plan.publicFile,"evidence/release/" ++ plan.publicFile,publicTxt),(policyRoot,"PUBLISH.toml","policy/PUBLISH.toml",policyTxt),(includeRoot,includeRel,includeAnchor,inc)] do
      match ← readInput root rel anchor with
      | .error f => return .ofFindings #[f]
      | .ok now => if now != expected then return failAt "input_malformed" [anchor] "publication inputs changed during judgment"
    IO.FS.writeFile (work / "BOUND.tsv") s!"cut_tree_sha256\t{digest}\npublish_plan_sha256\t{Base.Sha256.digest planTxt.toUTF8}\npolicy_sha256\t{Base.Sha256.digest policyTxt.toUTF8}\npublic_inventory_sha256\t{Base.Sha256.digest publicTxt.toUTF8}\n"
    -- The owner's rule: the state said plainly. Each accepted link by name, then the count, only once inputs are bound.
    for r in accepted do
      IO.println ("ACCEPTED no_private_history " ++ r.source ++ " -> " ++ r.target ++ " (" ++ PublishAccepted.ruling ++ "): " ++ PublishAccepted.reason)
    if !accepted.isEmpty then
      IO.println ("ACCEPTED no_private_history: " ++ toString accepted.size ++ " link(s) to targets outside the cut accepted by name (" ++ PublishAccepted.ruling ++ ")")
    return .ofFindings (fs.foldl (fun acc f => if acc.any (·.key == f.key) then acc else acc.push f) #[])
  catch _ => return fail "input_unreadable:cut" "cannot read or stage publication inputs"
  finally
    if let some work := ← workRef.get then
      try removePathRec work catch _ => pure ()

/-- Preserve ordinary semantic anchors. Text which cannot be a key segment
    (for example a numeric reference or a colon-bearing input field) receives
    a content anchor, with its original identity retained in the message. -/
def core (inp : CoreIn) : IO CoreOut := Shared.withTreeInputs inp do
  let out ← runCore inp
  return {out with findings := out.findings.map fun f =>
    -- ADAPT E-d (TWIN of A23/A28/A41 `safeKeys`; MERGE-RULES M6): re-anchor only an offending segment by `hashAnchor`.
    if (keyLint f.key).isNone then f else
      match f.key.splitOn ":" with
      | cause :: anchors =>
        let fixA := fun (a : String) => if (anchorForm? a).isSome then a else hashAnchor a
        {key := mkKey (if isCauseName cause then cause else "input_malformed") (anchors.map fixA),
         msg := f.msg ++ " (anchor " ++ f.key ++ ")"}
      | [] => f}

def control : Control := {
  id := "B-22", family := "release", scope := "global",
  control := "Publication exposes no private engine history", redWhen := "history, a private ancestor or a private link is publishable",
  upstream := "fresh cut, public commit inventory and publish policy", release := "v1",
  note := "Fresh bounded native cut; evidence and policy arrive through CoreIn; frozen chain gaps in NOTES.md",
  edges := #[{id := "no_private_history", fromPats := #["book:I", "public-docs", "release-inputs", "policy", "checker"], toPat := "release:v1", check := "no_private_history", status := .built, order := 390}],
  routes := #[{check := "no_private_history", clean := "testdata/chain/B-22/clean", plant := "testdata/chain/B-22/plant-bundle", target := "release:v1", key := "history_bundle:history/engine.bundle"}],
  plants := #[
    {check := "no_private_history", fixture := "testdata/chain/B-22/plant-include-type", target := "release:v1", key := "input_malformed:policy/PUBLISH.toml"},
    {check := "no_private_history", fixture := "testdata/chain/B-22/plant-json-link", target := "release:v1", key := "private_link:facts.json:h215a680d0ad0"},
    {check := "no_private_history", fixture := "testdata/chain/B-22/plant-extensionless-link", target := "release:v1", key := "private_link:LICENSE:h215a680d0ad0"},
    {check := "no_private_history", fixture := "testdata/chain/B-22/plant-dot-segments", target := "release:v1", key := "private_link:book/I/01.md:h20977acfbda6"},
    {check := "no_private_history", fixture := "testdata/chain/B-22/plant-root-query", target := "release:v1", key := "private_link:book/I/01.md:h5435857139d9"},
    {check := "no_private_history", fixture := "testdata/chain/B-22/plant-numeric-parent", target := "release:v1", key := "private_parent:h468d019ea812"},
    {check := "no_private_history", fixture := "testdata/chain/B-22/plant-binary-magic", target := "release:v1", key := "history_bundle:history/data.bin"},
    {check := "no_private_history", fixture := "testdata/chain/B-22/plant-encoded-link", target := "release:v1", key := "private_link:book/I/01.md:hcfcd627d9d47"},
    {check := "no_private_history", fixture := "testdata/chain/B-22/plant-credential-link", target := "release:v1", key := "private_link:book/I/01.md:h32a59af31d6e"},
    {check := "no_private_history", fixture := "testdata/chain/B-22/plant-ssh-link", target := "release:v1", key := "private_link:book/I/01.md:hee0ee5c60263"},
    {check := "no_private_history", fixture := "testdata/chain/B-22/plant-parent", target := "release:v1", key := "private_parent:he26d2da3ab58"},
    {check := "no_private_history", fixture := "testdata/chain/B-22/plant-link", target := "release:v1", key := "private_link:book/I/01.md:h8760746d8ba2"},
    {check := "no_private_history", fixture := "testdata/chain/B-22/plant-path", target := "release:v1", key := "private_path:book/I/01.md:h3d187a73b989"},
    {check := "no_private_history", fixture := "testdata/chain/B-22/plant-commit", target := "release:v1", key := "private_commit:book/I/01.md:he26d2da3ab58"},
    {check := "no_private_history", fixture := "testdata/chain/B-22/plant-magic", target := "release:v1", key := "history_bundle:history/data.bin"},
    {check := "no_private_history", fixture := "testdata/chain/B-22/plant-metadata", target := "release:v1", key := "git_metadata:history/.gitmodules"},
    {check := "no_private_history", fixture := "testdata/chain/B-22/plant-plan-unbound", target := "release:v1", key := "plan_unbound"},
    {check := "no_private_history", fixture := "testdata/chain/B-22/plant-missing-plan", target := "release:v1", key := "input_missing:evidence/release/publish-plan.toml"},
    {check := "no_private_history", fixture := "testdata/chain/B-22/plant-unreadable-plan", target := "release:v1", key := "input_unreadable:evidence/release/publish-plan.toml"},
    {check := "no_private_history", fixture := "testdata/chain/B-22/plant-empty-plan", target := "release:v1", key := "input_empty:evidence/release/publish-plan.toml"},
    {check := "no_private_history", fixture := "testdata/chain/B-22/plant-missing-public", target := "release:v1", key := "input_missing:evidence/release/public-commits.txt"},
    {check := "no_private_history", fixture := "testdata/chain/B-22/plant-unreadable-public", target := "release:v1", key := "input_unreadable:evidence/release/public-commits.txt"},
    {check := "no_private_history", fixture := "testdata/chain/B-22/plant-empty-public", target := "release:v1", key := "input_empty:evidence/release/public-commits.txt"},
    {check := "no_private_history", fixture := "testdata/chain/B-22/plant-missing-policy", target := "release:v1", key := "input_missing:policy/PUBLISH.toml"},
    {check := "no_private_history", fixture := "testdata/chain/B-22/plant-unreadable-policy", target := "release:v1", key := "input_unreadable:policy/PUBLISH.toml"},
    {check := "no_private_history", fixture := "testdata/chain/B-22/plant-empty-policy", target := "release:v1", key := "input_empty:policy/PUBLISH.toml"},
    {check := "no_private_history", fixture := "testdata/chain/B-22/plant-missing-include", target := "release:v1", key := "input_missing:policy/BOOK-I-INCLUDE.txt"},
    {check := "no_private_history", fixture := "testdata/chain/B-22/plant-unreadable-include", target := "release:v1", key := "input_unreadable:policy/BOOK-I-INCLUDE.txt"},
    {check := "no_private_history", fixture := "testdata/chain/B-22/plant-empty-include", target := "release:v1", key := "input_empty:policy/BOOK-I-INCLUDE.txt"},
    {check := "no_private_history", fixture := "testdata/chain/B-22/plant-malformed-plan", target := "release:v1", key := "input_malformed:evidence/release/publish-plan.toml"},
    {check := "no_private_history", fixture := "testdata/chain/B-22/plant-malformed-public", target := "release:v1", key := "input_malformed:evidence/release/public-commits.txt"},
    {check := "no_private_history", fixture := "testdata/chain/B-22/plant-malformed-policy", target := "release:v1", key := "input_malformed:policy/PUBLISH.toml"},
    {check := "no_private_history", fixture := "testdata/chain/B-22/plant-missing-evidence", target := "release:v1", key := "input_missing:--evidence"},
    {check := "no_private_history", fixture := "testdata/chain/B-22/plant-missing-policy-dir", target := "release:v1", key := "input_missing:--policy"},
    {check := "no_private_history", fixture := "testdata/chain/B-22/plant-cut-failed", target := "release:v1", key := "cut_failed"},
    {check := "no_private_history", fixture := "testdata/chain/B-22/plant-www-link", target := "release:v1", key := "private_link:book/I/01.md:hf8a34e86ca3c"},
    -- ADAPT E-e: the public list reversed with a blank line, and a public parent first, give the same key.
    {check := "no_private_history", fixture := "testdata/chain/B-22/plant-public-order", target := "release:v1", key := "private_parent:he26d2da3ab58"}
  ],
  inputs := #["--evidence:release/publish-plan.toml", "--evidence:release/public-commits.txt", "--policy:PUBLISH.toml", "--policy:BOOK-I-INCLUDE.txt or v1/book-I-include.txt", "every included cut byte", "MANIFEST.tsv"],
  causes := #["cut_failed", "git_metadata", "history_bundle", "private_parent", "plan_unbound", "private_link", "private_commit", "private_path", "accepted_stale"],
  cores := #[("no_private_history", .global core)]
}
end V1.Controls.B22

/-! ## Adapter -/
