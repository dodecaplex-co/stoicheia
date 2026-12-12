import V1.Controls.B18

namespace V1.Controls.B19
open V1 V1.Chain V1.Controls B06 B18

/-! ## Core -/

/-- The shipped running checker sources. Candidate-local v1 is used only in explicit fixture mode. -/
def sourceVersion (inp : CoreIn) : CheckM String := do
  let root ← if inp.fixtureMode then pure (inp.tree / "v1") else do
    let some root ← checkerInstallRoot? | stop (inputMissing "checker/install" "installed checker required")
    pure root
  let action : IO (Except Finding (Array (String × String))) := do
    try
      -- S5 wave 2, B-19 hole 2: the include list must be a regular file. A symlink (which may point outside the
      -- checker) or a FIFO (whose read would block) is refused before it is opened.
      let md ← try (root / "book-I-include.txt").symlinkMetadata catch e =>
        match e with
        | .noFileOrDirectory .. => return .error (inputMissing "checker/book-I-include.txt" "include absent")
        | _ => return .error (inputUnreadable "checker/book-I-include.txt" "include unreadable")
      if md.type != .file then
        return .error (inputUnreadable "checker/book-I-include.txt" "include list is a symlink or not a regular file")
      let includeText ← readUtf8File (root / "book-I-include.txt")
      let .ok txt := includeText | return .error (inputUnreadable "checker/book-I-include.txt" "include unreadable")
      let rules := (splitNonEmptyLines txt).filter (fun s => !s.startsWith "#")
      if rules.isEmpty then return .error (inputEmpty "checker/book-I-include.txt" "empty include list")
      let es ← walkTreeEntries root defaultSkipDirs
      let mut out := #[]
      for (rel, kind) in es do
        let path := "v1/" ++ rel
        let mut included := false
        for r in rules do
          let pat := Verify.Pattern.parse r
          if pat.matches path then included := !pat.exclusion
        if included then
          if kind != .file then return .error (inputUnreadable path "nonregular checker source")
          out := out.push (path, sha256Hex (← IO.FS.readBinFile (root / rel)))
      if out.isEmpty then return .error (inputEmpty "checker/sources" "no shipped checker sources")
      return .ok out
    catch _ => return .error (inputUnreadable "checker/sources" "checker source read failed")
  let sources ← checked (← action)
  return sha256Hex (String.join (sources.toList.map (fun (p, h) => p ++ "\t" ++ h ++ "\n"))).toUTF8

def core (inp : CoreIn) : IO CoreOut := finish do
  let la := "evidence/release/line.toml"
  let ta := "evidence/release/tag-request.toml"
  let l ← evidenceToml inp "release/line.toml"
  let t ← evidenceToml inp "release/tag-request.toml"
  let line ← str la l "line"
  let version ← str la l "version_sha256"
  let switched ← str la l "switched_at"
  let ruling ← str la l "ruling"
  let requested ← str ta t "requested_at"
  let requestVersion ← str ta t "line_version_sha256"
  require la (line == "v1" && isHexLower64 version && !ruling.isEmpty)
  require ta (isHexLower64 requestVersion)
  let some sw := parseRfc3339 switched | malformed la
  let some rq := parseRfc3339 requested | malformed ta
  let some evidence := valField? l "evidence" >>= valDict? | malformed la
  if evidence.isEmpty then stop (inputEmpty la "switch record must name evidence")
  let _ ← checked (← readPolicy inp "AUTHORITY.toml")
  let authority ← checked (← inp.authority)
  let some evidenceRoot := inp.evidence? | stop (inputMissing "--evidence" "switch evidence packet required")
  -- S5 wave 2, B-19 hole 1: switch evidence is read inside B-19's declared `--evidence:release` (the
  -- `release-inputs` node: `release/` without `release/cut/` and `release/public-before/`), path by path from the
  -- root's real path (a root alias is accepted, as `Core.readOutside` does), refusing any symlink or non-regular entry
  -- on the way. Nothing else under `--evidence` is walked.
  let realRootAction : IO (Except Finding System.FilePath) := do
    try
      let p ← IO.FS.realPath evidenceRoot
      if (← p.symlinkMetadata).type != .dir then return .error (inputUnreadable "--evidence" "evidence root is not a directory")
      return .ok p
    catch e =>
      match e with
      | .noFileOrDirectory .. => return .error (inputMissing "--evidence" "evidence root absent")
      | _ => return .error (inputUnreadable "--evidence" "evidence root unreadable")
  let realRoot ← checked (← realRootAction)
  let mut fs := #[]
  for (path, value) in evidence do
    let some hash := valStr? value | malformed la
    require la (canonicalRel path && isHexLower64 hash && path.startsWith "release/" &&
      !path.startsWith "release/cut/" && !path.startsWith "release/public-before/")
    -- Missing/unreadable bytes remain input failures; mismatching available bytes are a substantive red.
    let anchor := "evidence/" ++ path
    let action : IO (Except Finding ByteArray) := do
      try
        let parts := (path.splitOn "/").toArray
        let mut p := realRoot
        for i in [:parts.size] do
          p := p / parts[i]!
          let m ← try p.symlinkMetadata catch e =>
            match e with
            | .noFileOrDirectory .. => return .error (inputMissing anchor "switch evidence absent")
            | _ => return .error (inputUnreadable anchor "switch evidence path unreadable")
          if m.type == .symlink || (i + 1 < parts.size && m.type != .dir) || (i + 1 == parts.size && m.type != .file) then
            return .error (inputUnreadable anchor "switch evidence is not a regular file")
        return .ok (← IO.FS.readBinFile p)
      catch _ => return .error (inputUnreadable anchor "switch evidence bytes unreadable")
    let bytes ← checked (← action)
    if bytes.isEmpty then stop (inputEmpty anchor "empty switch evidence")
    if sha256Hex bytes != hash then fs := fs.push (finding "no_switch_evidence" s!"switch evidence digest differs: {path}")
  let grant := "line:v1:" ++ String.ofList (version.toList.take 16)
  let grants := authority.grants grant
  if !grants.contains ruling then fs := fs.push (finding "unapproved" "switch ruling is not eligible for this line version")
  if rq.le sw then fs := fs.push (finding "switch_after_tag" "tag request must strictly follow switch")
  -- S5 wave 2, B-19 hole 3: switched into service means the switch has happened by the evaluation time `--at`.
  if authority.evalAt?.any (fun now => !sw.le now) then
    fs := fs.push (finding "switch_pending" "switch is not yet in service at the evaluation time")
  if requestVersion != version then fs := fs.push (finding "line_version_mismatch" "tag request names another line version")
  if version != (← sourceVersion inp) then fs := fs.push (finding "line_not_current" "running shipped checker differs from switched version")
  return fs




def control : Control := {
  id := "B-19", family := "release", scope := "global"
  control := "line_switched", redWhen := "release input violates the owner-ruled invariant"
  upstream := "registered input nodes", release := "v1"
  note := "Offline tier-file control; external policy and evidence; bounded process reads only"
  edges := #[{
    id := "line_switched", fromPats := #["release-inputs", "policy", "checker", "evaluation"], toPat := "release:v1"
    check := "line_switched", status := .built, order := 830 }]
  routes := #[{
    check := "line_switched", clean := "testdata/chain/B-19/clean"
    plant := "testdata/chain/B-19/plant-order", target := "release:v1", key := "switch_after_tag" }]
  causes := #["no_switch_evidence", "unapproved", "switch_after_tag", "switch_pending", "line_version_mismatch", "line_not_current"]
  inputs := #["--policy:AUTHORITY.toml", "--evidence:release/line.toml", "--evidence:release/tag-request.toml", "--evidence:release", "--at", "checker/**", "v1/**"]
  cores := #[("line_switched", .global core)]
  plants := #[
    { check := "line_switched", fixture := "testdata/chain/B-19/plant-request-missing", target := "release:v1", key := "input_missing:evidence/release/tag-request.toml" },
    { check := "line_switched", fixture := "testdata/chain/B-19/plant-switch-missing", target := "release:v1", key := "input_missing:evidence/release/switch.txt" },
    { check := "line_switched", fixture := "testdata/chain/B-19/plant-include-missing", target := "release:v1", key := "input_missing:checker/book-I-include.txt" },
    { check := "line_switched", fixture := "testdata/chain/B-19/plant-sources-empty", target := "release:v1", key := "input_empty:checker/sources" },
    { check := "line_switched", fixture := "testdata/chain/B-19/plant-version", target := "release:v1", key := "line_version_mismatch" },
    { check := "line_switched", fixture := "testdata/chain/B-19/plant-current", target := "release:v1", key := "line_not_current" },
    { check := "line_switched", fixture := "testdata/chain/B-19/plant-switch-evidence", target := "release:v1", key := "no_switch_evidence" },
    { check := "line_switched", fixture := "testdata/chain/B-19/plant-authority-schema", target := "release:v1", key := "input_malformed:policy/AUTHORITY.toml" },
    { check := "line_switched", fixture := "testdata/chain/B-19/plant-future", target := "release:v1", key := "unapproved" },
    { check := "line_switched", fixture := "testdata/chain/B-19/plant-fraction", target := "release:v1", key := "unapproved" },
    { check := "line_switched", fixture := "testdata/chain/B-19/plant-retired", target := "release:v1", key := "unapproved" },
    { check := "line_switched", fixture := "testdata/chain/B-19/plant-no-at", target := "release:v1", key := "input_missing:--at" },
    { check := "line_switched", fixture := "testdata/chain/B-19/plant-reordered", target := "release:v1", key := "switch_after_tag" },
    { check := "line_switched", fixture := "testdata/chain/B-19/plant-pending", target := "release:v1", key := "switch_pending" },
    { check := "line_switched", fixture := "testdata/chain/B-19/plant-policy-missing", target := "release:v1", key := "input_missing:policy/AUTHORITY.toml" },
    { check := "line_switched", fixture := "testdata/chain/B-19/plant-evidence-missing", target := "release:v1", key := "input_missing:evidence/release/line.toml" },
    { check := "line_switched", fixture := "testdata/chain/B-19/plant-policy-empty", target := "release:v1", key := "input_empty:policy/AUTHORITY.toml" },
    { check := "line_switched", fixture := "testdata/chain/B-19/plant-evidence-empty", target := "release:v1", key := "input_empty:evidence/release/line.toml" },
    { check := "line_switched", fixture := "testdata/chain/B-19/plant-policy-malformed", target := "release:v1", key := "input_malformed:policy/AUTHORITY.toml" },
    { check := "line_switched", fixture := "testdata/chain/B-19/plant-evidence-malformed", target := "release:v1", key := "input_malformed:evidence/release/line.toml" },
    { check := "line_switched", fixture := "testdata/chain/B-19/plant-policy-unreadable", target := "release:v1", key := "input_unreadable:policy/AUTHORITY.toml" },
    { check := "line_switched", fixture := "testdata/chain/B-19/plant-evidence-unreadable", target := "release:v1", key := "input_unreadable:evidence/release/line.toml" },
    { check := "line_switched", fixture := "testdata/chain/B-19/plant-no-policy", target := "release:v1", key := "input_missing:--policy" },
    { check := "line_switched", fixture := "testdata/chain/B-19/plant-no-evidence", target := "release:v1", key := "input_missing:--evidence" },
  ]
}

end V1.Controls.B19

/-! ## Adapter -/
-- The frozen engine generates the adapter from control.cores.
