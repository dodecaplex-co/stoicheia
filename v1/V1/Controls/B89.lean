import V1.Controls.A25

namespace V1.Controls.B89
open V1.Chain A25

structure Role where
  name : String
  paths : Array String
  minFiles : Nat
  deriving Inhabited
structure SecurityPolicy where
  root : String
  roles : Array Role
  deriving Inhabited
structure ReviewFinding where
  id : String
  severity : String
  disposition : String
  deriving Inhabited
structure SecurityReview where
  id : String
  kind : String
  reportPath : String
  reportSha : String
  files : Array (String × String)
  findings : Array ReviewFinding
  deriving Inhabited

private def parsePolicy (txt : String) : Except Finding SecurityPolicy := do
  let a := "policy/SECURITY.toml"
  let v ← parseTomlStrict a txt
  onlyKeys a v #["authority", "root", "role"]
  let _ ← field a v "authority"
  let root ← field a v "root"
  let rs ← listField a v "role"
  if rs.isEmpty then throw (inputEmpty a "no security-sensitive roles")
  let mut seen := #[]
  let mut roles := #[]
  for r in rs do
    onlyKeys a r #["name", "paths", "min_files"]
    let name ← field a r "name"
    if !#["engine", "keys", "ci", "verify", "push-path", "dlp"].contains name || seen.contains name then
      throw (inputMalformed a "unknown or duplicate role")
    seen := seen.push name
    let paths ← (← listField a r "paths").mapM fun v => do
      let some p := valStr? v | throw (inputMalformed a "non-string role glob")
      if !safeRel p || p.contains '[' || p.contains ']' then
        throw (inputMalformed a "role glob must use only *, **, ? and canonical relative path components")
      return p
    if paths.isEmpty then throw (inputEmpty a "role has no path globs")
    let minFiles ← natField a r "min_files"
    roles := roles.push { name, paths, minFiles }
  return { root, roles }

private def rulingItem (s : String) : Bool :=
  let ps := s.splitOn "."
  ps.length == 2 && (ps[0]!).startsWith "R" &&
    ((ps[0]!).toList.drop 1).length >= 2 && ((ps[0]!).toList.drop 1).all Char.isDigit &&
    !(ps[1]!).isEmpty && (ps[1]!).toList.all Char.isDigit

private def parseReviews (txt : String) : Except Finding (Array SecurityReview) := do
  let a := "evidence/process/security-reviews.toml"
  let v ← parseTomlStrict a txt
  onlyKeys a v #["review"]
  let rs ← listField a v "review"
  if rs.isEmpty then throw (inputEmpty a "no security reviews")
  let mut seen := #[]
  let mut out := #[]
  for r in rs do
    onlyKeys a r #["id", "kind", "reviewer", "at", "report", "files", "finding"]
    let id ← field a r "id"
    let kind ← field a r "kind"
    let _ ← field a r "reviewer"
    let atS ← field a r "at"
    if (parseRfc3339 atS).isNone || seen.contains id then throw (inputMalformed a "duplicate id or invalid review time")
    seen := seen.push id
    let report ← field a r "report"
    let ps := report.splitOn "@"
    if ps.length != 2 || !safeRel (ps.headD "") || !hexDigest (ps[1]!) then
      throw (inputMalformed a "report must be canonical packet-relative path@sha256")
    let fs ← listField a r "files"
    if fs.isEmpty then throw (inputEmpty a "review covers no files")
    let mut fileSeen := #[]
    let mut files := #[]
    for f in fs do
      onlyKeys a f #["path", "sha256"]
      let p ← field a f "path"
      let sha ← field a f "sha256"
      if !safeRel p || !hexDigest sha || fileSeen.contains p then throw (inputMalformed a "duplicate path or invalid file digest")
      fileSeen := fileSeen.push p
      files := files.push (p, sha)
    let findingsV ← match valField? r "finding" with
      | none => pure #[] -- An explicit review may have no findings.
      | some fv => require (valList? fv) (inputMalformed a "finding is not an array")
    let mut findingSeen := #[]
    let mut findings := #[]
    for f in findingsV do
      onlyKeys a f #["id", "severity", "disposition"]
      let fid ← field a f "id"
      let severity ← field a f "severity"
      let disposition ← field a f "disposition"
      if findingSeen.contains fid || !#["blocking", "major", "minor", "info"].contains severity ||
          !(#["fixed", "open", "accepted"].contains disposition || disposition.startsWith "accepted:") then
        throw (inputMalformed a "duplicate finding id or unknown severity/disposition")
      if #["minor", "info"].contains severity && disposition.startsWith "accepted" &&
          !(disposition.startsWith "accepted:" && rulingItem (String.ofList (disposition.toList.drop 9))) then
        throw (inputMalformed a "accepted disposition must name a ruling item")
      findingSeen := findingSeen.push fid
      findings := findings.push { id := fid, severity, disposition }
    out := out.push { id, kind, reportPath := ps.headD "", reportSha := ps[1]!, files, findings }
  return out

/-- Glob matching uses a bounded dynamic program. * and ? never cross /; ** can. -/
def glob (pat path : String) : Bool := Id.run do
  let ps := pat.toList.toArray
  let cs := path.toList.toArray
  let mut dp := Array.replicate (cs.size + 1) false
  dp := dp.set! 0 true
  let mut i := 0
  while i < ps.size do
    let mut next := Array.replicate (cs.size + 1) false
    if ps[i]! == '*' then
      let double := i + 1 < ps.size && ps[i+1]! == '*'
      for j in [:cs.size+1] do
        if dp[j]! || (j > 0 && next[j-1]! && (double || cs[j-1]! != '/')) then
          next := next.set! j true
      -- **/ also matches zero directory components.
      if double && i + 2 < ps.size && ps[i+2]! == '/' then
        for j in [:cs.size+1] do
          if dp[j]! then next := next.set! j true
        -- Consume the slash in a separate state, preserving the zero-dir route below.
        let mut slash := dp
        for j in [1:cs.size+1] do
          if cs[j-1]! == '/' && next[j-1]! then slash := slash.set! j true
        next := slash
        i := i + 1
      i := i + (if double then 2 else 1)
    else
      for j in [1:cs.size+1] do
        if dp[j-1]! && (ps[i]! == cs[j-1]! || ps[i]! == '?' && cs[j-1]! != '/') then
          next := next.set! j true
      i := i + 1
    dp := next
  return dp[cs.size]!

private def rootDir (inp : CoreIn) (name : String) : InputM (System.FilePath × String) := do
  if name == "tree" then
    let realTree ← ExceptT.mk (do
      try return .ok (← IO.FS.realPath inp.tree)
      catch _ => return .error (inputUnreadable "security/root" "cannot resolve tree root"))
    return (realTree, "")
  -- Frozen CLI has no --security-root. Only packet-contained, digested snapshots are accepted.
  if !name.startsWith "evidence:" then throw (inputMalformed "policy/SECURITY.toml" "root must be tree or evidence:<snapshot path>")
  let rel := String.ofList (name.toList.drop 9)
  if !safeRel rel then throw (inputMalformed "policy/SECURITY.toml" "invalid snapshot root")
  let some ep := inp.evidence? | throw (inputMissing "--evidence" "security snapshot required")
  let anchor := "evidence/" ++ rel
  let realEp ← ExceptT.mk (do
    try return .ok (← IO.FS.realPath ep)
    catch
    | .noFileOrDirectory .. => return .error (inputMissing anchor "security snapshot absent")
    | _ => return .error (inputUnreadable anchor "cannot resolve evidence root"))
  -- Check every root component without following links, distinguishing absent from non-directory/symlink/unreadable.
  let mut cur := realEp
  for part in rel.splitOn "/" do
    cur := cur / part
    let md ← ExceptT.mk (do
      try return .ok (← cur.symlinkMetadata)
      catch
      | .noFileOrDirectory .. => return .error (inputMissing anchor "security snapshot absent")
      | _ => return .error (inputUnreadable anchor "cannot inspect snapshot root"))
    if md.type == .symlink then throw (inputUnreadable anchor "symlink in snapshot root")
    if md.type != .dir then throw (inputUnreadable anchor "snapshot root is not a directory")
  return (cur, anchor ++ "/")

private def evaluate (inp : CoreIn) : InputM (Array Finding) := do
  let pt ← ExceptT.mk (readPolicy inp "SECURITY.toml")
  let p ← liftE (parsePolicy pt)
  let (root, labelPrefix) ← rootDir inp p.root
  let rt ← ExceptT.mk (readEvidence inp "process/security-reviews.toml")
  let rs ← liftE (parseReviews rt)
  -- The judged tree is walked by its own rules (`treeSha256`, the node files): no `.git`, `.lake`, `.v1-work` or
  -- `.test-work` at any depth, no `.DS_Store`, so a built or Finder-touched checkout is judged on its sources.
  -- A packet snapshot is data and is walked whole, as the packet is digested (FROZEN-FIRST part 7, item 8).
  let entriesResult : Except Finding (Array (String × WalkEntryKind)) ← liftM do
    try return .ok (← if labelPrefix.isEmpty then walkTreeEntries root else walkTreeEntries root [] [] true)
    catch _ => return .error (inputUnreadable (if labelPrefix.isEmpty then "security/root" else labelPrefix ++ "root") "cannot list security root")
  let entries ← liftE entriesResult
  -- That walk leaves those folders and `.DS_Store` out of the judged tree, so a role glob naming one as a path
  -- segment (`.git/hooks/*`) could select nothing there: its files would be neither reviewed nor seen. Such a policy
  -- is refused, never satisfied by the role's other files (S5 wave 2, B-89 advisory F2).
  if labelPrefix.isEmpty then
    for role in p.roles do
      if role.paths.any (fun pat => (pat.splitOn "/").any (fun seg => (".DS_Store" :: defaultSkipDirs).contains seg)) then
        throw (inputMalformed "policy/SECURITY.toml" "role glob names a folder the tree walk leaves out")
  let globCovers (pat path : String) : Bool := Id.run do
    if glob pat path then return true
    let segs := pat.splitOn "/"
    for k in [1:segs.length] do
      let pref := String.intercalate "/" (segs.take k)
      if glob pref path then return true
      if (pref.splitOn "**").length > 1 && glob (pref ++ "/**") path then return true
    let parts := pat.splitOn "**"
    if parts.length > 1 && glob (parts.headD "" ++ "**") path then return true
    return false
  let mut selected := #[]
  let mut fs := #[]
  for role in p.roles do
    let matched := entries.filter (fun (path, _) => role.paths.any (glob · path))
    for pat in role.paths do
      if !pat.contains '*' && !pat.contains '?' && !entries.any (fun (path, _) => path == pat) then
        fs := fs.push (inputMissing (identity (labelPrefix ++ pat)) "explicit role file absent")
    for (path, kind) in entries do
      -- The anchor goes through `identity`, as every other path key here (S5 wave 2, B-89 F1: a bare `v1` is no anchor).
      if kind != .file && role.paths.any (globCovers · path) then throw (inputUnreadable (identity (labelPrefix ++ path)) "role matches a symlink or special file")
    if matched.size < role.minFiles then
      fs := fs.push (finding "role_empty" [identity role.name] "role globs match fewer than min_files")
    for (path, _) in matched do
      if !selected.contains path then selected := selected.push path
  -- Every report named by the packet is an input, including historical reviews that
  -- do not cover current role bytes. Validate it once, before matching current files.
  let some ep := inp.evidence? | throw (inputMissing "--evidence" "review reports required")
  let realEp ← ExceptT.mk (do
    try return .ok (← IO.FS.realPath ep)
    catch _ => return .error (inputUnreadable "--evidence" "cannot resolve evidence root"))
  for r in rs do
    let report : Except Finding ByteArray ← liftM ((bytes realEp r.reportPath ("evidence/" ++ r.reportPath)).run)
    match report with
    | .error f => fs := fs.push f; fs := fs.push (finding "report_missing" [identity r.id] "report unavailable")
    | .ok rb =>
      if Base.Sha256.digest rb != r.reportSha then
        fs := fs.push (finding "report_missing" [identity r.id] "report digest differs")
  for path in selected do
    let b ← bytes root path (labelPrefix ++ path)
    let sha := Base.Sha256.digest b
    let covering := rs.filter (fun r => r.files.contains (path, sha))
    let security := covering.filter (·.kind == "security-review")
    if covering.isEmpty then fs := fs.push (finding "unreviewed" [identity path, "current_bytes"] "current bytes have no review")
    else if security.isEmpty then fs := fs.push (finding "wrong_kind" [identity path] "current bytes have only another review kind")
    for r in covering do
      for f in r.findings do
        if #["blocking", "major"].contains f.severity &&
            (f.disposition == "open" || f.disposition.startsWith "accepted" &&
              !(f.disposition.startsWith "accepted:" && rulingItem (String.ofList (f.disposition.toList.drop 9)))) then
          let key := mkKey "open_finding" [identity r.id, identity f.id]
          if !fs.any (·.key == key) then fs := fs.push { key, msg := "blocking/major finding unresolved or acceptance names no ruling item" }
  return fs

def core (inp : CoreIn) : IO CoreOut := do
  match ← (evaluate inp).run with
  | .ok fs => return .ofFindings fs
  | .error f => return .ofFindings #[f]
private def plant (dir key : String) : PlantDecl :=
  { check := "security_review", fixture := "testdata/chain/B-89/" ++ dir, target := "release:v1", key }
def control : Control := {
  id := "B-89"
  family := "reviews"
  scope := "release"
  control := "Security-sensitive current bytes have security reviews with no open blocking findings"
  redWhen := "review missing, wrong kind, stale, unresolved, or report absent"
  upstream := "checker, process, policy, evidence, foundations, unit sources"
  release := "all"
  edges := #[{
    id := "security_review", fromPats := #["checker", "process", "policy", "evidence", "foundations", "bookzero", "facts", "public-docs", "proof:u", "text:u", "record:u", "page:u", "commentary:u", "figures:u", "companions", "index", "overlaps", "certificate", "graph", "axioms-doc"]
    toPat := "release:v1", check := "security_review", status := .built, order := 1330 }]
  routes := #[{ check := "security_review", clean := "testdata/chain/B-89/clean", plant := "testdata/chain/B-89/plant-code-review", target := "release:v1", key := "wrong_kind:Elements.lean" }]
  plants := #[
    plant "plant-open-blocking" "open_finding:ReviewAlpha:FindingAlpha", plant "plant-stale" "unreviewed:Elements.lean:current_bytes",
    plant "plant-report-missing" "report_missing:ReviewAlpha", plant "plant-report-digest" "report_missing:ReviewAlpha",
    plant "plant-role-empty" "role_empty:verify", plant "plant-accepted-empty" "open_finding:ReviewAlpha:FindingAlpha",
    plant "plant-policy-missing" "input_missing:policy/SECURITY.toml", plant "plant-policy-empty" "input_empty:policy/SECURITY.toml",
    plant "plant-policy-malformed" "input_malformed:policy/SECURITY.toml", plant "plant-policy-unreadable" "input_unreadable:policy/SECURITY.toml",
    plant "plant-review-missing" "input_missing:evidence/process/security-reviews.toml",
    plant "plant-review-malformed" "input_malformed:evidence/process/security-reviews.toml",
    plant "plant-root-missing" "input_missing:evidence/process/security-root",
    plant "plant-reordered" "open_finding:ReviewAlpha:FindingAlpha"
    , plant "plant-unrelated-report" "report_missing:ReviewBeta"
    , plant "plant-minor-accepted-malformed" "input_malformed:evidence/process/security-reviews.toml"
  ]
  inputs := #["Elements.lean", "--policy:SECURITY.toml", "--evidence:process/security-reviews.toml", "--evidence:review report paths", "--evidence:security snapshot", "policy role globs under tree"]
  causes := #["unreviewed", "wrong_kind", "open_finding", "report_missing", "role_empty"]
  compared := #[{ check := "security_review", input := "Elements.lean" }]
  cores := #[("security_review", .global core)]
}
end V1.Controls.B89

/-! ## Adapter -/
-- Tier file: All.allChecks builds fileCoreAdapter from control.cores.
