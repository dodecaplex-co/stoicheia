import V1.Controls.A25
import Lean.Data.Json

namespace V1.Controls.B88
open V1.Chain A25

/-- I0 (CONFLICTS part 7, as W03's X07): the parseTsvStrict twin is gone, but B-88's rule is stricter than Core part
    7's (every empty field refused, not only an empty last one; a CR refused), so B-88 keeps it under its own name. -/
private def strictTsv (anchor txt : String) (header : Array String) : Except Finding (Array (Array String)) := do
  let ls := txt.splitOn "\n"
  let ls := if ls.getLast? == some "" then ls.dropLast else ls
  if ls.isEmpty then throw (inputEmpty anchor "empty TSV")
  if ((ls.headD "").splitOn "\t").toArray != header then throw (inputMalformed anchor "wrong TSV header")
  let mut out := #[]
  for line in ls.drop 1 do
    let xs := (line.splitOn "\t").toArray
    if xs.size != header.size || xs.any (fun s => s.isEmpty || s.contains '\r') then
      throw (inputMalformed anchor "ragged, blank or empty TSV field")
    out := out.push xs
  if out.isEmpty then throw (inputEmpty anchor "TSV has no rows")
  return out

structure Merge where
  pr : Nat
  branch : String
  head : String
  merged : Instant
  deriving Inhabited
private def gitSha (s : String) : Bool :=
  s.length == 40 && s.toList.all (fun c => c.isDigit || ('a' ≤ c && c ≤ 'f'))
private def instant (a s : String) : Except Finding Instant :=
  require (parseRfc3339 s) (inputMalformed a "invalid RFC 3339 time")
private def merges (obs : Observation) (start : Instant) : Except Finding (Array Merge) := do
  let a := "evidence/landing/MERGED.private.json"
  let bad := inputMalformed a "malformed private-main merged PR observation"
  let mainRequest := match obs.request.splitOn "?" with
    | [resource, query] => resource.startsWith "GET " && resource.endsWith "/pulls" &&
        ((query.splitOn "&").filter (·.startsWith "base=")) == ["base=main"]
    | _ => false
  if obs.repo != "private" || obs.status != 200 || !mainRequest then throw bad
  let captured ← instant a obs.observed_at
  let js ← match obs.body with
    | .arr xs => pure xs
    | _ => (obs.body.getObjValAs? (Array Lean.Json) "pull_requests").mapError (fun _ => bad)
  let mut out := #[]
  let mut seen := #[]
  for j in js do
    -- The pulls list the request names (`state=closed`) also holds pull requests closed unmerged, with
    -- `"merged_at": null` (and often `"merge_commit_sha": null`): no merge, so nothing to review. Any other
    -- non-string `merged_at` stays malformed below.
    match j.getObjVal? "merged_at" with
    | .ok .null => continue
    | _ => pure ()
    let pr ← (j.getObjValAs? Nat "number").mapError (fun _ => bad)
    let head ← (j.getObjVal? "head").mapError (fun _ => bad)
    let branch ← (head.getObjValAs? String "ref").mapError (fun _ => bad)
    let sha ← (head.getObjValAs? String "sha").mapError (fun _ => bad)
    let mergeSha ← (j.getObjValAs? String "merge_commit_sha").mapError (fun _ => bad)
    let mergedAt ← (j.getObjValAs? String "merged_at").mapError (fun _ => bad)
    let m ← instant a mergedAt
    if pr == 0 || branch.isEmpty || branch.toList.any Char.isWhitespace ||
        !gitSha sha || !gitSha mergeSha || seen.contains pr || !m.le captured then throw bad
    seen := seen.push pr
    if start.le m then out := out.push { pr, branch, head := sha, merged := m }
  return out

structure Review where
  branch : String
  head : String
  content : String
  atTime : Instant
  id : String
  verdict : String
  obligation : String
  deriving Inhabited
private def parseReviews (txt : String) : Except Finding (Array Review) := do
  let a := "evidence/landing/REVIEWS.tsv"
  let rs ← strictTsv a txt #["branch", "head_sha", "content_sha256", "review_at", "review_id", "verdict", "obligation"]
  let mut seen := #[]
  let mut out := #[]
  for r in rs do
    let atTime ← instant a r[3]!
    if !gitSha r[1]! || !hexDigest r[2]! || seen.contains r[4]! || r[0]!.toList.any Char.isWhitespace ||
        r[6]!.toList.any Char.isWhitespace then
      throw (inputMalformed a "invalid review digest, branch or duplicate review id")
    if out.any (fun old => old.branch == r[0]! && old.atTime.le atTime && atTime.le old.atTime) then
      throw (inputMalformed a "reviews of one branch have an ambiguous identical timestamp")
    seen := seen.push r[4]!
    out := out.push { branch := r[0]!, head := r[1]!, content := r[2]!, atTime, id := r[4]!, verdict := r[5]!, obligation := r[6]! : Review }
  return out

private def evaluate (inp : CoreIn) : InputM (Array Finding) := do
  let wt ← ExceptT.mk (readPolicy inp "WINDOW.toml")
  let w ← liftE (parseTomlStrict "policy/WINDOW.toml" wt)
  liftE (onlyKeys "policy/WINDOW.toml" w #["window_start", "authority"])
  let startS ← liftE (field "policy/WINDOW.toml" w "window_start")
  let _ ← liftE (field "policy/WINDOW.toml" w "authority")
  let start ← liftE (instant "policy/WINDOW.toml" startS)
  let mt ← ExceptT.mk (readEvidence inp "landing/MERGED.private.json")
  let obs ← liftE (readObservation "evidence/landing/MERGED.private.json" mt)
  let ms ← liftE (merges obs start)
  let bt ← ExceptT.mk (readEvidence inp "landing/BRANCHES.tsv")
  let bs ← liftE (strictTsv "evidence/landing/BRANCHES.tsv" bt #["pr", "branch", "head_sha", "merged_at", "content_sha256"])
  let mut seenPr := #[]
  for b in bs do
    let some pn := b[0]!.toNat? | throw (inputMalformed "evidence/landing/BRANCHES.tsv" "invalid PR number")
    let _ ← liftE (instant "evidence/landing/BRANCHES.tsv" b[3]!)
    if pn == 0 || seenPr.contains pn || !gitSha b[2]! || !hexDigest b[4]! then
      throw (inputMalformed "evidence/landing/BRANCHES.tsv" "duplicate PR or malformed digest")
    seenPr := seenPr.push pn
  let rt ← ExceptT.mk (readEvidence inp "landing/REVIEWS.tsv")
  let rs ← liftE (parseReviews rt)
  let mut fs := #[]
  if ms.isEmpty then fs := fs.push (finding "empty" ["window"] "no merged PR in release window")
  for m in ms do
    let branch := identity m.branch
    let add := fun c msg => finding c [branch] msg
    let rows := bs.filter (fun r => r[0]!.toNat? == some m.pr)
    let some b := rows[0]? | fs := fs.push (add "branch_unlisted" "merged PR has no branch-content row"); continue
    let bTime ← liftE (instant "evidence/landing/BRANCHES.tsv" b[3]!)
    if b[1]! != m.branch || b[2]! != m.head || !bTime.le m.merged || !m.merged.le bTime then
      fs := fs.push (add "branch_unlisted" "branch row does not bind observed PR head and merge instant")
    let branchMerges := (ms.filter (·.branch == m.branch)).qsort (fun a b =>
      if a.merged.le b.merged && b.merged.le a.merged then a.pr < b.pr else !b.merged.le a.merged)
    let ownerPr := fun (r : Review) =>
      match branchMerges.find? (fun bm => r.atTime.le bm.merged) with
      | some bm => bm.pr
      | none => (branchMerges[branchMerges.size - 1]!).pr
    let reviews := (rs.filter (fun r => r.branch == m.branch && ownerPr r == m.pr)).qsort (fun x y =>
      if x.atTime.le y.atTime && y.atTime.le x.atTime then x.id < y.id else !y.atTime.le x.atTime)
    if reviews.isEmpty then fs := fs.push (add "review_missing" "no recorded review"); continue
    let latest := reviews[reviews.size-1]!
    if !latest.atTime.le m.merged then fs := fs.push (add "review_after_checkin" "latest review is after merge")
    if latest.content != b[4]! then fs := fs.push (add "review_stale" "reviewed content differs from merged content")
    if !#["PASS", "FIXED"].contains latest.verdict then fs := fs.push (add "review_not_passed" "latest review did not pass")
    let mut prior := #[]
    for r in reviews do
      if prior.contains r.content && r.obligation == "initial" then
        fs := fs.push (add "review_duplicated" "unchanged content reviewed without new obligation")
      prior := prior.push r.content
  return fs

def core (inp : CoreIn) : IO CoreOut := do
  match ← (evaluate inp).run with
  | .ok fs => return .ofFindings fs
  | .error f => return .ofFindings #[f]
private def plant (dir key : String) : PlantDecl :=
  { check := "branch_review", fixture := "testdata/chain/B-88/" ++ dir, target := "release:v1", key }
def control : Control := {
  id := "B-88"
  family := "reviews"
  scope := "release"
  control := "Each landing branch reviewed on merged content before check-in"
  redWhen := "review missing, stale, late, failed or repeated without obligation"
  upstream := "evidence, policy"
  release := "all"
  edges := #[{ id := "branch_review", fromPats := #["evidence", "policy"], toPat := "release:v1", check := "branch_review", status := .built, order := 1320 }]
  routes := #[{ check := "branch_review", clean := "testdata/chain/B-88/clean", plant := "testdata/chain/B-88/plant-stale", target := "release:v1", key := "review_stale:land/b" }]
  plants := #[
    plant "plant-missing-review" "review_missing:land/a", plant "plant-duplicate" "review_duplicated:land/a",
    plant "plant-late" "review_after_checkin:land/a", plant "plant-not-passed" "review_not_passed:land/a",
    plant "plant-unlisted" "branch_unlisted:land/a", plant "plant-window-empty" "empty:window",
    plant "plant-evidence-missing" "input_missing:evidence/landing/MERGED.private.json",
    plant "plant-evidence-empty" "input_empty:evidence/landing/MERGED.private.json",
    plant "plant-evidence-malformed" "input_malformed:evidence/landing/MERGED.private.json",
    plant "plant-evidence-unreadable" "input_unreadable:evidence/landing/MERGED.private.json",
    plant "plant-window-missing" "input_missing:policy/WINDOW.toml", plant "plant-reordered" "review_stale:land/b"
    , plant "plant-observation-scope" "input_malformed:evidence/landing/MERGED.private.json"
  ]
  inputs := #["--evidence:landing/MERGED.private.json", "--evidence:landing/BRANCHES.tsv", "--evidence:landing/REVIEWS.tsv", "--policy:WINDOW.toml"]
  causes := #["empty", "branch_unlisted", "review_missing", "review_after_checkin", "review_stale", "review_not_passed", "review_duplicated"]
  cores := #[("branch_review", .global core)]
}
end V1.Controls.B88

/-! ## Adapter -/
-- Tier file: All.allChecks builds fileCoreAdapter from control.cores.
