import V1.Controls.B05

namespace V1.Controls.B24
open V1 V1.Chain V1.Controls B05

/-! ## Core -/

structure ReadEvent where
  phase : String
  atTime : Instant
  observation : String
  deriving Inhabited

/-- Events are parsed before selection: malformed unrelated rows cannot hide in the packet. -/
def events (txt : String) : Except Finding (Instant × Array ReadEvent) := do
  let anchor := "evidence/cutover/EVENTS.jsonl"
  let mut lines := (txt.replace "\r\n" "\n").splitOn "\n"
  if lines.getLast? == some "" then lines := lines.dropLast
  if lines.isEmpty then throw (inputEmpty anchor "no cutover events")
  let mut configured : Option Instant := none
  let mut reads := #[]
  for line in lines do
    let j ← json anchor line
    if !object j then throw (inputMalformed anchor "event must be an object")
    let event ← requiredStr anchor j "event"
    let target ← requiredStr anchor j "target"
    let atTime ← instant anchor (← requiredStr anchor j "at")
    if target == "public-main" then
      if event == "configured" then
        if configured.isSome then throw (inputMalformed anchor "duplicate public-main configuration event")
        configured := some atTime
      else if event == "ruleset_read" then
        let phase ← requiredStr anchor j "phase"
        if !(#["cutover", "pretag"].contains phase) || reads.any (·.phase == phase) then
          throw (inputMalformed anchor "unknown or duplicate read phase")
        let observation ← requiredStr anchor j "observation"
        if observation != s!"rulesets/public-main.{phase}.json" then
          throw (inputMalformed anchor "read event names the wrong observation path")
        reads := reads.push { phase, atTime, observation }
  let some start := configured | throw (inputMalformed anchor "no public-main configured event")
  return (start, reads)

/-- A manifest row must pin the reviewed main policy in the cut. -/
def manifestPolicy (txt digest : String) : Except Finding Bool := do
  let anchor := "MANIFEST.tsv"
  let lines := splitNonEmptyLines txt
  if lines[0]? != some "path\tsha256" then throw (inputMalformed anchor "bad manifest header")
  let mut seen : Array String := #[]
  let mut pinned := false
  for line in lines.toList.drop 1 do
    match line.splitOn "\t" with
    | [p, d] =>
      if !canonicalRel p || !isHexLower64 d || seen.contains p then throw (inputMalformed anchor "invalid or repeated manifest row")
      seen := seen.push p
      if p == "docs/rulesets/lean.json" && d == digest then pinned := true
    | _ => throw (inputMalformed anchor "invalid manifest row")
  return pinned

/-- The expected main policy itself must require the Lean workflow from main with no bypass. -/
def mainPolicy (j : Lean.Json) : Bool := Id.run do
  if str j "target" != some "branch" || str j "enforcement" != some "active" then return false
  if arr j "bypass_actors" != some #[] then return false
  let refs := field j "conditions" >>= (field · "ref_name")
  if !(refs >>= (arr · "include")).any (·.contains (.str "~DEFAULT_BRANCH")) ||
      !(refs >>= (arr · "exclude")).any Array.isEmpty then return false
  let some rules := arr j "rules" | return false
  return rules.any fun r => str r "type" == some "workflows" &&
    (field r "parameters" >>= (arr · "workflows")).any (fun ws => ws.any (fun w =>
      str w "path" == some ".github/workflows/lean.yml" && str w "ref" == some "refs/heads/main"))

def check (inp : CoreIn) : CheckM (Array Finding) := do
  let now ← parsed (evaluation inp)
  let afterMinutes ← minutesPolicy inp "main_cutover_read_minutes"
  let beforeMinutes ← minutesPolicy inp "main_pretag_read_minutes"
  let policyTxt ← ExceptT.mk (readAt inp.tree "docs/rulesets/lean.json" "docs/rulesets/lean.json")
  let approved ← parsed (json "docs/rulesets/lean.json" policyTxt)
  if !object approved then throw (inputMalformed "docs/rulesets/lean.json" "policy must be a JSON object")
  let manifest ← ExceptT.mk (readAt inp.tree "MANIFEST.tsv" "MANIFEST.tsv")
  let pinned ← parsed (manifestPolicy manifest (sha policyTxt))
  let (configured, reads) ← parsed (events (← evidence inp "cutover/EVENTS.jsonl"))
  let mut fs := #[]
  if !pinned then fs := fs.push (fail "policy_unpinned" ["docs/rulesets/lean.json"])
  if !mainPolicy approved then fs := fs.push (fail "policy_invalid" ["docs/rulesets/lean.json"])
  for phase in #["cutover", "pretag"] do
    if !reads.any (·.phase == phase) then fs := fs.push (fail "read_event_absent" [phase])
  if reads.size != 2 then return fs
  let cut := reads.find? (·.phase == "cutover") |>.get!
  let pre := reads.find? (·.phase == "pretag") |>.get!
  let cutTxt ← evidence inp cut.observation
  let cutJ ← parsed (json ("evidence/" ++ cut.observation) cutTxt)
  let some body := field cutJ "body" | throw (inputMalformed ("evidence/" ++ cut.observation) "missing body")
  let id ← parsed (rulesetId ("evidence/" ++ cut.observation) body)
  for e in #[cut, pre] do
    let obs ← observation inp e.observation "public" s!"/rulesets/{id}"
    if !object obs.body then throw (inputMalformed ("evidence/" ++ e.observation) "body must be an object")
    let t ← parsed (instant ("evidence/" ++ e.observation) obs.observed_at)
    if !(t.le e.atTime && e.atTime.le t) then fs := fs.push (fail "read_timing" [e.phase])
    if normalizeRuleset obs.body != normalizeRuleset approved then fs := fs.push (fail "policy_differs" [e.phase])
  let listed ← observation inp "rulesets/public-list.pretag.json" "public" "/rulesets?includes_parents=true"
  let _ ← parsed (validateListing "evidence/rulesets/public-list.pretag.json" listed.body)
  let lt ← parsed (instant "evidence/rulesets/public-list.pretag.json" listed.observed_at)
  if !effective listed.body id "branch" then fs := fs.push (fail "not_effective" ["public-main"])
  if !within configured cut.atTime afterMinutes then fs := fs.push (fail "read_timing" ["cutover"])
  if !cut.atTime.le pre.atTime || !within pre.atTime now beforeMinutes || !within lt now beforeMinutes then
    fs := fs.push (fail "read_timing" ["pretag"])
  return fs

def core (inp : CoreIn) : IO CoreOut := do
  match ← (check inp).run with
  | .error f => return CoreOut.ofFindings #[f]
  | .ok fs => return CoreOut.ofFindings fs


def extraPlants : Array PlantDecl := #[
    { check := "main_ruleset", fixture := "testdata/chain/B-24/plant-response-id", target := "release:v1", key := "input_malformed:evidence/rulesets/public-main.pretag.json" },
    { check := "main_ruleset", fixture := "testdata/chain/B-24/plant-queue", target := "release:v1", key := "policy_differs:cutover" },
    { check := "main_ruleset", fixture := "testdata/chain/B-24/plant-timing", target := "release:v1", key := "read_timing:cutover" },
    { check := "main_ruleset", fixture := "testdata/chain/B-24/plant-stale", target := "release:v1", key := "read_timing:pretag" },
    { check := "main_ruleset", fixture := "testdata/chain/B-24/plant-reorder", target := "release:v1", key := "policy_differs:cutover" },
    { check := "main_ruleset", fixture := "testdata/chain/B-24/plant-missing-at", target := "release:v1", key := "input_missing:--at" },
    { check := "main_ruleset", fixture := "testdata/chain/B-24/plant-notiming", target := "release:v1", key := "input_missing:policy/TAG-POLICY.toml" },
    { check := "main_ruleset", fixture := "testdata/chain/B-24/plant-missing-policy", target := "release:v1", key := "input_missing:docs/rulesets/lean.json" },
    { check := "main_ruleset", fixture := "testdata/chain/B-24/plant-malformed", target := "release:v1", key := "input_malformed:evidence/cutover/EVENTS.jsonl" },
    { check := "main_ruleset", fixture := "testdata/chain/B-24/plant-empty", target := "release:v1", key := "input_empty:evidence/cutover/EVENTS.jsonl" },
    { check := "main_ruleset", fixture := "testdata/chain/B-24/plant-unreadable", target := "release:v1", key := "input_unreadable:evidence/cutover/EVENTS.jsonl" }
]

def control : Control := {
  id := "B-24"
  family := "release"
  scope := "release"
  control := "Main ruleset read after configuration and before tag matches the pinned policy"
  redWhen := "missing read, policy mismatch, ineffective ruleset or invalid timing"
  upstream := "book:I, index, evidence, cutover, policy, evaluation"
  release := "v1"
  edges := #[{
    id := "main_ruleset"
    fromPats := #["book:I", "index", "evidence", "cutover", "policy", "evaluation"]
    toPat := "release:v1"
    check := "main_ruleset"
    status := .built
    order := 920
  }]
  routes := #[{
    check := "main_ruleset"
    clean := "testdata/chain/B-24/clean"
    plant := "testdata/chain/B-24/plant-noread"
    target := "release:v1"
    key := "read_event_absent:cutover"
  }]
  plants := extraPlants
  inputs := #["docs/rulesets/lean.json", "MANIFEST.tsv", "--evidence:cutover/EVENTS.jsonl", "--evidence:rulesets", "--policy:TAG-POLICY.toml", "--at"]
  causes := #["policy_unpinned", "policy_invalid", "read_event_absent", "policy_differs", "read_timing", "not_effective"]
  cores := #[("main_ruleset", .global core)]
}
end V1.Controls.B24

/-! ## Adapter -/
-- File-tier adapter generated by All.allChecks.
