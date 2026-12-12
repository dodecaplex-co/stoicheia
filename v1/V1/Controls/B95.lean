import V1.Controls.B05

namespace V1.Controls.B95
open V1 V1.Chain V1.Controls B05

/-! ## Core -/

structure PrivatePolicy where
  contexts : Array String
  integration : Option Nat
  workflow : Option Lean.Json
  bypass : Array Lean.Json
  freshness : Nat

/-- Simple check names retain their spelling; opaque context identifiers use their text hash. -/
def contextAnchor (context : String) : String :=
  let readable := match anchorForm? context with
    | some "word" | some "name" | some "path" => true
    | _ => false
  if readable && context != "B-95" && !context.contains ':' then context else hashAnchor context

def privatePolicy (txt : String) : Except Finding PrivatePolicy := do
  let anchor := "policy/private-required.toml"
  let d ← toml anchor txt
  let some cs := valField? d "contexts" >>= valList? | throw (inputMalformed anchor "contexts required")
  let some contexts := cs.mapM valStr? | throw (inputMalformed anchor "contexts must be strings")
  if contexts.isEmpty || contexts.any String.isEmpty || contexts.size != (contexts.toList.eraseDups).length then
    throw (inputMalformed anchor "nonempty, unique check contexts required")
  let integration ← match valField? d "integration_id" with
    | none => pure none
    | some (.int i) => if i > 0 then pure (some i.toNat) else throw (inputMalformed anchor "invalid integration_id")
    | _ => throw (inputMalformed anchor "invalid integration_id")
  let workflow ← match valField? d "workflow" with
    | none => pure none
    | some w =>
      let some path := valFieldStr? w "path" | throw (inputMalformed anchor "workflow.path required")
      let some ref := valFieldStr? w "ref" | throw (inputMalformed anchor "workflow.ref required")
      let some (.int repo) := valField? w "repository_id" | throw (inputMalformed anchor "workflow.repository_id required")
      if !path.startsWith ".github/workflows/" || !canonicalRel path || ref != "refs/heads/main" || repo <= 0 then
        throw (inputMalformed anchor "workflow must pin path, main ref and repository id")
      pure (some (Lean.Json.mkObj [("path", .str path), ("ref", .str ref), ("repository_id", Lean.toJson repo.toNat)]))
  if integration.isNone && workflow.isNone then throw (inputMalformed anchor "record the check pin as currently set")
  let some (.int minutes) := valField? d "freshness_minutes" | throw (inputMalformed anchor "freshness_minutes required")
  if minutes <= 0 then throw (inputMalformed anchor "positive freshness required")
  let some bs := valField? d "bypass_actors" >>= valList? | throw (inputMalformed anchor "bypass_actors required")
  let mut bypass := #[]
  for b in bs do
    let some typ := valFieldStr? b "actor_type" | throw (inputMalformed anchor "invalid bypass actor")
    let some (.int id) := valField? b "actor_id" | throw (inputMalformed anchor "invalid bypass id")
    let some mode := valFieldStr? b "bypass_mode" | throw (inputMalformed anchor "invalid bypass mode")
    if id < 0 || !actorName typ || mode.isEmpty then throw (inputMalformed anchor "invalid bypass actor")
    bypass := bypass.push (Lean.Json.mkObj [("actor_type", .str typ), ("actor_id", Lean.toJson id.toNat), ("bypass_mode", .str mode)])
  return { contexts, integration, workflow, bypass, freshness := minutes.toNat }

def check (inp : CoreIn) : CheckM (Array Finding) := do
  let now ← parsed (evaluation inp)
  let .str mode ← tagPolicy inp "private_pin" | throw (inputMalformed "policy/TAG-POLICY.toml" "private_pin must be text")
  if Base.text mode != "as-set-read-only" then throw (inputMalformed "policy/TAG-POLICY.toml" "private pin must record current settings read only")
  let p ← parsed (privatePolicy (← policy inp "private-required.toml"))
  let effectiveObs ← observation inp "rulesets/private-branch-rules.json" "private" "/rules/branches/main"
  let .ok rules := effectiveObs.body.getArr? | throw (inputMalformed "evidence/rulesets/private-branch-rules.json" "effective rules must be an array")
  let observed ← parsed (instant "evidence/rulesets/private-branch-rules.json" effectiveObs.observed_at)
  let mut fs := #[]
  if !within observed now p.freshness then fs := fs.push (fail "stale" ["evidence/rulesets/private-branch-rules.json"])
  let mut ids : Array Nat := #[]
  let mut checks : Array Lean.Json := #[]
  let mut workflows : Array Lean.Json := #[]
  let mut foundChecks := false
  for r in rules do
    let typ ← parsed (requiredStr "evidence/rulesets/private-branch-rules.json" r "type")
    if typ == "required_status_checks" || typ == "workflows" then
      let some id := nat r "ruleset_id" | throw (inputMalformed "evidence/rulesets/private-branch-rules.json" "contributing rule has no ruleset id")
      let source ← parsed (requiredStr "evidence/rulesets/private-branch-rules.json" r "ruleset_source")
      if source.isEmpty then throw (inputMalformed "evidence/rulesets/private-branch-rules.json" "empty ruleset source")
      if !ids.contains id then ids := ids.push id
      let some params := field r "parameters" | throw (inputMalformed "evidence/rulesets/private-branch-rules.json" "missing parameters")
      if typ == "required_status_checks" then
        foundChecks := true
        if bool params "strict_required_status_checks_policy" != some true then fs := fs.push (fail "not_strict" ["main"])
        checks := checks ++ (← parsed (requiredArr "evidence/rulesets/private-branch-rules.json" params "required_status_checks"))
      else
        workflows := workflows ++ (← parsed (requiredArr "evidence/rulesets/private-branch-rules.json" params "workflows"))
  if !foundChecks then fs := fs.push (fail "required_checks_absent" ["main"])
  for c in checks do
    let _ ← parsed (requiredStr "evidence/rulesets/private-branch-rules.json" c "context")
    if let some app := field c "integration_id" then
      if app != .null && !app.getNat?.isOk then
        throw (inputMalformed "evidence/rulesets/private-branch-rules.json" "invalid check integration id")
  for w in workflows do
    let _ ← parsed (requiredStr "evidence/rulesets/private-branch-rules.json" w "path")
    let _ ← parsed (requiredStr "evidence/rulesets/private-branch-rules.json" w "ref")
    if (nat w "repository_id").isNone then
      throw (inputMalformed "evidence/rulesets/private-branch-rules.json" "workflow has no repository id")
  let workflowPinned := p.workflow.any fun expected => workflows.any fun w =>
    str w "path" == str expected "path" && str w "ref" == str expected "ref" && nat w "repository_id" == nat expected "repository_id"
  for context in p.contexts do
    let checkRows := checks.filter (fun c => str c "context" == some context)
    if checkRows.isEmpty then fs := fs.push (fail "check_missing" ["main", contextAnchor context])
    if !checkRows.any (fun c => p.integration.any (fun i => nat c "integration_id" == some i)) && !workflowPinned then
      fs := fs.push (fail "check_source_unpinned" ["main"])
  for id in ids do
    let rel := s!"rulesets/private-ruleset-{id}.json"
    let o ← observation inp rel "private" s!"/rulesets/{id}"
    if !object o.body || nat o.body "id" != some id then throw (inputMalformed ("evidence/" ++ rel) "wrong contributing ruleset id/body")
    let t ← parsed (instant ("evidence/" ++ rel) o.observed_at)
    if !within t now p.freshness then fs := fs.push (fail "stale" ["evidence/" ++ rel])
    if str o.body "enforcement" != some "active" then fs := fs.push (fail "not_enforced" [hashAnchor (toString id)])
    let bypass ← parsed (requiredArr ("evidence/" ++ rel) o.body "bypass_actors")
    for b in bypass do
      if !(str b "actor_type").any actorName || (nat b "actor_id").isNone ||
          !(str b "bypass_mode").any (!·.isEmpty) then
        throw (inputMalformed ("evidence/" ++ rel) "malformed bypass actor")
      if !p.bypass.contains b then fs := fs.push (fail "bypass" [str b "actor_type" |>.getD "Actor", hashAnchor (toString (nat b "actor_id" |>.getD 0))])
  -- R613.2 also requires reading classic protection. 404 is recorded absence, never a missing observation.
  let classic ← observationAny inp "rulesets/private-protection.json" "private" "/branches/main/protection"
  let ct ← parsed (instant "evidence/rulesets/private-protection.json" classic.observed_at)
  if !within ct now p.freshness then fs := fs.push (fail "stale" ["evidence/rulesets/private-protection.json"])
  if classic.status != 200 && classic.status != 404 then throw (inputMalformed "evidence/rulesets/private-protection.json" "protection read must return 200 or 404")
  if !object classic.body then throw (inputMalformed "evidence/rulesets/private-protection.json" "protection body must be an object")
  return fs

def core (inp : CoreIn) : IO CoreOut := do
  match ← (check inp).run with
  | .error f => return CoreOut.ofFindings #[f]
  | .ok fs => return CoreOut.ofFindings fs


def extraPlants : Array PlantDecl := #[
    { check := "private_ruleset", fixture := "testdata/chain/B-95/plant-check-missing", target := "release:v1", key := "check_missing:main:verify" },
    { check := "private_ruleset", fixture := "testdata/chain/B-95/plant-actor-schema", target := "release:v1", key := "input_malformed:evidence/rulesets/private-ruleset-9.json" },
    { check := "private_ruleset", fixture := "testdata/chain/B-95/plant-malformed-check", target := "release:v1", key := "input_malformed:evidence/rulesets/private-branch-rules.json" },
    { check := "private_ruleset", fixture := "testdata/chain/B-95/plant-loose", target := "release:v1", key := "not_strict:main" },
    { check := "private_ruleset", fixture := "testdata/chain/B-95/plant-bypass", target := "release:v1", key := "bypass:OrganizationAdmin:h6b86b273ff34" },
    { check := "private_ruleset", fixture := "testdata/chain/B-95/plant-no-check", target := "release:v1", key := "required_checks_absent:main" },
    { check := "private_ruleset", fixture := "testdata/chain/B-95/plant-stale", target := "release:v1", key := "stale:evidence/rulesets/private-branch-rules.json" },
    { check := "private_ruleset", fixture := "testdata/chain/B-95/plant-reorder", target := "release:v1", key := "not_strict:main" },
    { check := "private_ruleset", fixture := "testdata/chain/B-95/plant-missing-at", target := "release:v1", key := "input_missing:--at" },
    { check := "private_ruleset", fixture := "testdata/chain/B-95/plant-missing-contributor", target := "release:v1", key := "input_missing:evidence/rulesets/private-ruleset-9.json" },
    { check := "private_ruleset", fixture := "testdata/chain/B-95/plant-missing-classic", target := "release:v1", key := "input_missing:evidence/rulesets/private-protection.json" },
    { check := "private_ruleset", fixture := "testdata/chain/B-95/plant-malformed", target := "release:v1", key := "input_malformed:evidence/rulesets/private-branch-rules.json" },
    { check := "private_ruleset", fixture := "testdata/chain/B-95/plant-empty", target := "release:v1", key := "input_empty:evidence/rulesets/private-branch-rules.json" },
    { check := "private_ruleset", fixture := "testdata/chain/B-95/plant-unreadable", target := "release:v1", key := "input_unreadable:evidence/rulesets/private-branch-rules.json" }
]

def control : Control := {
  id := "B-95"
  family := "release"
  scope := "release"
  control := "Private main requires strict checks with the currently observed source pin"
  redWhen := "missing strict check, unpinned source, ineffective ruleset, bypass or stale observation"
  upstream := "evidence, policy, evaluation"
  release := "v1"
  -- R603.14's fold table, bound by X10 `registryCoverage` (lane relfolds, gofaster8; RELGATE X20): B-94, every
  -- required CI job passes on the landing content. The required jobs are policy/private-required.toml's contexts: one
  -- the ruleset does not require is `check_missing` (`required_checks_absent`: no required-checks rule), one whose
  -- reporting source is not pinned `check_source_unpinned`, a ruleset that is not strict (a pass on another head)
  -- `not_strict`, one not enforced `not_enforced`, an unlisted bypass actor `bypass`, an observation past the policy's
  -- freshness `stale`. This check reads the settings, not job results: with none of them, main takes no head whose
  -- required jobs did not pass on it.
  folds := #["B-94"]
  edges := #[{
    id := "private_ruleset"
    fromPats := #["evidence", "policy", "evaluation"]
    toPat := "release:v1"
    check := "private_ruleset"
    status := .built
    order := 930
  }]
  routes := #[{
    check := "private_ruleset"
    clean := "testdata/chain/B-95/clean"
    plant := "testdata/chain/B-95/plant-unpinned"
    target := "release:v1"
    key := "check_source_unpinned:main"
  }]
  plants := extraPlants
  inputs := #["--evidence:rulesets", "--policy:private-required.toml", "--policy:TAG-POLICY.toml", "--at"]
  causes := #["stale", "not_strict", "required_checks_absent", "check_missing", "check_source_unpinned", "not_enforced", "bypass"]
  cores := #[("private_ruleset", .global core)]
}
end V1.Controls.B95

/-! ## Adapter -/
-- File-tier adapter generated by All.allChecks.
