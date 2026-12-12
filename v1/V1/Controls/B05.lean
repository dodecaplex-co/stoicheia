import V1.Controls.Core
import V1.Controls.Adapt
import Lean.Data.Json.Parser

namespace V1.Controls.B05
open V1 V1.Chain V1.Controls

/-! ## Core -/

/-- Shared within W06; L7 may move these packet/ruleset helpers. No external process is used. -/
abbrev CheckM := ExceptT Finding IO

def fail (cause : String) (anchors : List String := []) (msg : String := "") : Finding :=
  { key := mkKey cause anchors, msg := if msg.isEmpty then cause else msg }

def canonicalRel (rel : String) : Bool :=
  !rel.isEmpty && !(System.FilePath.mk rel).isAbsolute && !rel.contains '\\' &&
  (rel.splitOn "/").all (fun s => !s.isEmpty && s != "." && s != "..")

/-- Refuse an alias at every component below the root; reads and digests see the same bytes. The root itself may be
    reached through an alias (`/tmp`, a linked home): the frozen resolver accepts it and digests its real path
    (`Inputs.lean`, `resolveDirInput`), so the reader starts from that real path, as part 7 does (review W06 fix 03,
    the same as review W05 fix 02). -/
def readAt (root : System.FilePath) (rel anchor : String) (allowEmpty : Bool := false) : IO (Except Finding String) := do
  if !canonicalRel rel then return .error (inputMalformed anchor "noncanonical relative input path")
  let mut p ← try IO.FS.realPath root catch _ => return .error (inputMissing anchor "missing input root")
  for part in rel.splitOn "/" do
    p := p / part
    if ← isSymlinkPath p then return .error (inputUnreadable anchor "symlink on input path")
  try
    let md ← p.symlinkMetadata
    if md.type != .file then return .error (inputUnreadable anchor "not a regular input file")
    if md.byteSize == 0 && !allowEmpty then return .error (inputEmpty anchor "empty input")
  catch _ => return .error (inputMissing anchor "missing input")
  match ← readUtf8File p with
  | .error _ => return .error (inputUnreadable anchor "unreadable or non-UTF-8 input")
  | .ok s => return .ok s

/-- JSON with duplicate object names refused, including nested names and escaped equivalents. -/
private partial def uniqueJson : Std.Internal.Parsec.String.Parser Lean.Json := do
  let c ← Std.Internal.Parsec.peek!
  let j ← if c == '{' then do
    Std.Internal.Parsec.skip
    Std.Internal.Parsec.String.ws
    let mut fields : Array (String × Lean.Json) := #[]
    if (← Std.Internal.Parsec.peek!) != '}' then
      repeat
        Std.Internal.Parsec.String.skipChar '"'
        let k ← Lean.Json.Parser.str
        if fields.any (·.1 == k) then Std.Internal.Parsec.fail "duplicate JSON key"
        Std.Internal.Parsec.String.ws
        Std.Internal.Parsec.String.skipChar ':'
        Std.Internal.Parsec.String.ws
        let v ← uniqueJson
        fields := fields.push (k, v)
        if (← Std.Internal.Parsec.peek!) != ',' then break
        Std.Internal.Parsec.skip
        Std.Internal.Parsec.String.ws
    Std.Internal.Parsec.String.skipChar '}'
    pure (Lean.Json.mkObj fields.toList)
  else if c == '[' then do
    Std.Internal.Parsec.skip
    Std.Internal.Parsec.String.ws
    let mut items := #[]
    if (← Std.Internal.Parsec.peek!) != ']' then
      repeat
        items := items.push (← uniqueJson)
        if (← Std.Internal.Parsec.peek!) != ',' then break
        Std.Internal.Parsec.skip
        Std.Internal.Parsec.String.ws
    Std.Internal.Parsec.String.skipChar ']'
    pure (Lean.Json.arr items)
  else Lean.Json.Parser.anyCore
  Std.Internal.Parsec.String.ws
  return j

def json (anchor txt : String) : Except Finding Lean.Json :=
  (Std.Internal.Parsec.String.Parser.run
    (do Std.Internal.Parsec.String.ws; let j ← uniqueJson; Std.Internal.Parsec.eof; pure j) txt).mapError
      (fun _ => inputMalformed anchor "invalid JSON or duplicate object key")

def field (j : Lean.Json) (k : String) : Option Lean.Json := (j.getObjVal? k).toOption
def str (j : Lean.Json) (k : String) : Option String := field j k >>= (·.getStr?.toOption)
def arr (j : Lean.Json) (k : String) : Option (Array Lean.Json) := field j k >>= (·.getArr?.toOption)
def nat (j : Lean.Json) (k : String) : Option Nat := field j k >>= (·.getNat?.toOption)
def bool (j : Lean.Json) (k : String) : Option Bool := field j k >>= (·.getBool?.toOption)
def object (j : Lean.Json) : Bool := j.getObj?.isOk

/-- GitHub actor-type identifiers are capital camel-case names, never arbitrary finding-key segments. -/
def actorName (s : String) : Bool :=
  match s.toList with
  | c :: rest => 'A' ≤ c && c ≤ 'Z' && rest.all Char.isAlphanum
  | [] => false

def requiredStr (anchor : String) (j : Lean.Json) (k : String) : Except Finding String := do
  let some s := str j k | throw (inputMalformed anchor s!"missing string {k}")
  if s.isEmpty then throw (inputMalformed anchor s!"empty string {k}")
  return s

def requiredArr (anchor : String) (j : Lean.Json) (k : String) : Except Finding (Array Lean.Json) := do
  let some a := arr j k | throw (inputMalformed anchor s!"missing array {k}")
  return a

def instant (anchor txt : String) : Except Finding Instant :=
  match parseRfc3339 txt with
  | some t => .ok t
  | none => .error (inputMalformed anchor "expected RFC3339 with seconds and offset")

def evaluation (inp : CoreIn) : Except Finding Instant := do
  let some txt := inp.at? | throw (inputMissing "--at" "pass --at ISO")
  instant "--at" txt

def within (start finish : Instant) (minutes : Nat) : Bool :=
  start.le finish && finish.le { start with secs := start.secs + Int.ofNat (minutes * 60) }

def evidence (inp : CoreIn) (rel : String) : CheckM String := ExceptT.mk (readEvidence inp rel)
def policy (inp : CoreIn) (rel : String) : CheckM String := ExceptT.mk (readPolicy inp rel)
def parsed {α : Type} (x : Except Finding α) : CheckM α := ExceptT.mk (pure x)
def toml (anchor txt : String) : Except Finding Base.Value := parseTomlStrict anchor txt
def sha (txt : String) : String := sha256Hex txt.toUTF8

def observationAny (inp : CoreIn) (rel repo endpoint : String) : CheckM Observation := do
  let anchor := "evidence/" ++ rel
  let o ← parsed (readObservation anchor (← evidence inp rel))
  let requestOk := o.request.startsWith "GET /repos/" ||
    (repo == "private" && endpoint.startsWith "/rulesets/" && o.request.startsWith "GET /orgs/")
  if o.repo != repo || !requestOk || !o.request.endsWith endpoint then
    throw (inputMalformed anchor "wrong repository, endpoint or HTTP status")
  if endpoint.startsWith "/rulesets/" then
    let expected := (String.ofList (endpoint.toList.drop "/rulesets/".length)).toNat?
    if expected.isNone || nat o.body "id" != expected then
      throw (inputMalformed anchor "response ruleset id differs from the requested ruleset")
  return o

def observation (inp : CoreIn) (rel repo endpoint : String) : CheckM Observation := do
  let o ← observationAny inp rel repo endpoint
  if o.status != 200 then throw (inputMalformed ("evidence/" ++ rel) "HTTP status must be 200")
  return o

/-- Normalize only the documented volatile fields and unordered rules/actors; preserve every other value. -/
def normalizeRuleset (j : Lean.Json) : Lean.Json := Id.run do
  let .ok fields := j.getObj? | return j
  let volatile := #["id", "node_id", "source", "source_type", "created_at", "updated_at", "_links", "current_user_can_bypass"]
  let mut result : List (String × Lean.Json) := []
  for (k, v) in fields.toArray do
    if !volatile.contains k then
      let v := if k == "rules" then
          match v.getArr? with
          | .ok xs => .arr (xs.qsort (fun a b =>
              let ka := str a "type" |>.getD ""
              let kb := str b "type" |>.getD ""
              ka < kb || (ka == kb && a.compress < b.compress)))
          | .error _ => v
        else if k == "bypass_actors" then
          match v.getArr? with
          | .ok xs => .arr (xs.qsort (fun a b =>
              let ka := str a "actor_type" |>.getD ""
              let kb := str b "actor_type" |>.getD ""
              ka < kb || (ka == kb && (nat a "actor_id" |>.getD 0) < (nat b "actor_id" |>.getD 0)) ||
                (ka == kb && nat a "actor_id" == nat b "actor_id" && a.compress < b.compress)))
          | .error _ => v
        else v
      result := (k, v) :: result
  return Lean.Json.mkObj result

/-- One owner policy value per table, each citing the accepted R613.2. Values are never defaults in code. -/
def tagPolicy (inp : CoreIn) (name : String) : CheckM Base.Value := do
  let anchor := "policy/TAG-POLICY.toml"
  let doc ← parsed (toml anchor (← policy inp "TAG-POLICY.toml"))
  let some row := valField? doc name | throw (inputMalformed anchor s!"missing {name}")
  if valFieldStr? row "ruling" != some "R613.2" then throw (inputMalformed anchor s!"{name} must cite R613.2")
  let some value := valField? row "value" | throw (inputMalformed anchor s!"missing {name}.value")
  return value

def minutesPolicy (inp : CoreIn) (name : String) : CheckM Nat := do
  let .int n ← tagPolicy inp name | throw (inputMalformed "policy/TAG-POLICY.toml" "window must be an integer")
  if n <= 0 then throw (inputMalformed "policy/TAG-POLICY.toml" "window must be positive")
  return n.toNat

/-- REVIEWED.tsv is strict and binds the exact bytes, irrespective of row order. -/
def reviewed (txt path digest : String) : Except Finding Bool := do
  let anchor := "policy/REVIEWED.tsv"
  let lines := (txt.replace "\r\n" "\n").splitOn "\n"
  let lines := if lines.getLast? == some "" then lines.dropLast else lines
  if lines.head? != some "path\tsha256\treviewer\tverdict" then throw (inputMalformed anchor "bad review header")
  if lines.length < 2 then throw (inputEmpty anchor "no review rows")
  let mut matched := false
  for line in lines.drop 1 do
    let cols := line.splitOn "\t"
    match cols with
    | [p, d, reviewer, verdict] =>
      if p.isEmpty || !isHexLower64 d || reviewer.isEmpty || !(#["PASS", "FAIL"].contains verdict) then
        throw (inputMalformed anchor "invalid review row")
      if p == path && d == digest && verdict == "PASS" then matched := true
    | _ => throw (inputMalformed anchor "invalid review row")
  return matched

/-- Validate the tag restrictions independently of equality with the policy. -/
def tagRules (body approved : Lean.Json) (a : String) : Except Finding (Array Finding) := do
  if !object body || !object approved then throw (inputMalformed a "ruleset body must be an object")
  let rules ← requiredArr a body "rules"
  for r in rules do
    let _ ← requiredStr a r "type"
  let bypass ← requiredArr a body "bypass_actors"
  let allowed ← requiredArr "policy/public-tags.json" approved "bypass_actors"
  if allowed.size != 1 then throw (inputMalformed "policy/public-tags.json" "exactly one approved tag actor required")
  let actor := allowed[0]!
  if !(str actor "actor_type").any actorName || (nat actor "actor_id").isNone || str actor "bypass_mode" != some "always" then
    throw (inputMalformed "policy/public-tags.json" "invalid approved tag actor")
  let mut fs := #[]
  if str body "target" != some "tag" || str body "enforcement" != some "active" then
    fs := fs.push (fail "not_enforced" ["public-tags"])
  let refs := field body "conditions" >>= (field · "ref_name")
  let includes := refs >>= (arr · "include")
  let excludes := refs >>= (arr · "exclude")
  if !includes.any (fun xs => xs.contains (.str "~ALL") || xs.contains (.str "refs/tags/*")) ||
      !excludes.any Array.isEmpty then fs := fs.push (fail "scope_partial" ["public-tags"])
  for typ in #["creation", "deletion", "update"] do
    if !rules.any (fun r => str r "type" == some typ) then fs := fs.push (fail "rule_missing" ["public-tags", typ])
  for b in bypass do
    if !object b || !(str b "actor_type").any actorName || (nat b "actor_id").isNone ||
        !(str b "bypass_mode").any (!·.isEmpty) then
      throw (inputMalformed a "malformed bypass actor")
    if b != actor then fs := fs.push (fail "bypass" [str b "actor_type" |>.getD "Actor", hashAnchor (toString (nat b "actor_id" |>.getD 0))])
  return fs

def rulesetId (anchor : String) (body : Lean.Json) : Except Finding Nat :=
  match nat body "id" with
  | some n => .ok n
  | none => .error (inputMalformed anchor "ruleset has no numeric id")

def effective (listing : Lean.Json) (id : Nat) (target : String) : Bool :=
  listing.getArr?.toOption.any fun xs => xs.any fun x =>
    nat x "id" == some id && str x "target" == some target && str x "enforcement" == some "active"

def validateListing (anchor : String) (body : Lean.Json) : Except Finding Unit := do
  let .ok xs := body.getArr? | throw (inputMalformed anchor "listing must be an array")
  for row in xs do
    let _ ← rulesetId anchor row
    let _ ← requiredStr anchor row "target"
    let _ ← requiredStr anchor row "enforcement"

def check (inp : CoreIn) : CheckM (Array Finding) := do
  let now ← parsed (evaluation inp)
  let window ← minutesPolicy inp "tag_read_minutes"
  let policyTxt ← policy inp "public-tags.json"
  let approved ← parsed (json "policy/public-tags.json" policyTxt)
  let reviewTxt ← policy inp "REVIEWED.tsv"
  let isReviewed ← parsed (reviewed reviewTxt "public-tags.json" (sha policyTxt))
  let cutoverTxt ← evidence inp "cutover/CUTOVER.toml"
  let cutDoc ← parsed (toml "evidence/cutover/CUTOVER.toml" cutoverTxt)
  let some commit := valFieldStr? cutDoc "commit" | throw (inputMalformed "evidence/cutover/CUTOVER.toml" "missing commit")
  if commit.isEmpty then throw (inputMalformed "evidence/cutover/CUTOVER.toml" "empty commit")
  let some startTxt := valFieldStr? cutDoc "at" | throw (inputMalformed "evidence/cutover/CUTOVER.toml" "missing at")
  let start ← parsed (instant "evidence/cutover/CUTOVER.toml" startTxt)
  let cut ← observation inp "rulesets/public-tags.cutover.json" "public" ("/rulesets/" ++ (← getRulesetSuffix inp))
  let id ← parsed (rulesetId "evidence/rulesets/public-tags.cutover.json" cut.body)
  let pre ← observation inp "rulesets/public-tags.pretag.json" "public" s!"/rulesets/{id}"
  let listed ← observation inp "rulesets/public-list.pretag.json" "public" "/rulesets?includes_parents=true"
  let _ ← parsed (validateListing "evidence/rulesets/public-list.pretag.json" listed.body)
  let cutTime ← parsed (instant "evidence/rulesets/public-tags.cutover.json" cut.observed_at)
  let preTime ← parsed (instant "evidence/rulesets/public-tags.pretag.json" pre.observed_at)
  let listTime ← parsed (instant "evidence/rulesets/public-list.pretag.json" listed.observed_at)
  let mut fs := #[]
  if !isReviewed then fs := fs.push (fail "unreviewed" ["policy"])
  for (phase, o) in #[("cutover", cut), ("pretag", pre)] do
    fs := fs ++ (← parsed (tagRules o.body approved s!"evidence/rulesets/public-tags.{phase}.json"))
    if normalizeRuleset o.body != normalizeRuleset approved then fs := fs.push (fail "policy_differs" ["public-tags"])
  if !effective listed.body id "tag" then fs := fs.push (fail "not_effective" ["public-tags"])
  if !start.le cutTime then fs := fs.push (fail "out_of_order" ["cutover"])
  if !cutTime.le preTime || !cutTime.le listTime then fs := fs.push (fail "out_of_order" ["pretag"])
  if !within preTime now window || !within listTime now window then fs := fs.push (fail "stale" ["pretag"])
  return fs
where
  getRulesetSuffix (inp : CoreIn) : CheckM String := do
    let txt ← evidence inp "rulesets/public-tags.cutover.json"
    let o ← parsed (readObservation "evidence/rulesets/public-tags.cutover.json" txt)
    let id ← parsed (rulesetId "evidence/rulesets/public-tags.cutover.json" o.body)
    return toString id

def core (inp : CoreIn) : IO CoreOut := do
  match ← (check inp).run with
  | .error f => return CoreOut.ofFindings #[f]
  | .ok fs => return CoreOut.ofFindings fs


def extraPlants : Array PlantDecl := #[
    { check := "tag_ruleset", fixture := "testdata/chain/B-05/plant-response-id", target := "release:v1", key := "input_malformed:evidence/rulesets/public-tags.pretag.json" },
    { check := "tag_ruleset", fixture := "testdata/chain/B-05/plant-actor-schema", target := "release:v1", key := "input_malformed:evidence/rulesets/public-tags.pretag.json" },
    { check := "tag_ruleset", fixture := "testdata/chain/B-05/plant-malformed-rule", target := "release:v1", key := "input_malformed:evidence/rulesets/public-tags.pretag.json" },
    { check := "tag_ruleset", fixture := "testdata/chain/B-05/plant-delete", target := "release:v1", key := "rule_missing:public-tags:deletion" },
    { check := "tag_ruleset", fixture := "testdata/chain/B-05/plant-bypass", target := "release:v1", key := "bypass:RepositoryRole:hef2d127de37b" },
    { check := "tag_ruleset", fixture := "testdata/chain/B-05/plant-stale", target := "release:v1", key := "stale:pretag" },
    { check := "tag_ruleset", fixture := "testdata/chain/B-05/plant-out-of-order", target := "release:v1", key := "out_of_order:cutover" },
    { check := "tag_ruleset", fixture := "testdata/chain/B-05/plant-scope", target := "release:v1", key := "scope_partial:public-tags" },
    { check := "tag_ruleset", fixture := "testdata/chain/B-05/plant-ineffective", target := "release:v1", key := "not_effective:public-tags" },
    { check := "tag_ruleset", fixture := "testdata/chain/B-05/plant-unreviewed", target := "release:v1", key := "unreviewed:policy" },
    { check := "tag_ruleset", fixture := "testdata/chain/B-05/plant-reorder", target := "release:v1", key := "rule_missing:public-tags:creation" },
    { check := "tag_ruleset", fixture := "testdata/chain/B-05/plant-missing-at", target := "release:v1", key := "input_missing:--at" },
    { check := "tag_ruleset", fixture := "testdata/chain/B-05/plant-missing-pretag", target := "release:v1", key := "input_missing:evidence/rulesets/public-tags.pretag.json" },
    { check := "tag_ruleset", fixture := "testdata/chain/B-05/plant-malformed", target := "release:v1", key := "input_malformed:evidence/rulesets/public-tags.cutover.json" },
    { check := "tag_ruleset", fixture := "testdata/chain/B-05/plant-empty", target := "release:v1", key := "input_empty:evidence/rulesets/public-tags.cutover.json" },
    { check := "tag_ruleset", fixture := "testdata/chain/B-05/plant-unreadable", target := "release:v1", key := "input_unreadable:evidence/rulesets/public-tags.cutover.json" }
]

def control : Control := {
  id := "B-05", family := "release", scope := "release"
  control := "Reviewed tag ruleset restricts creation, update and deletion"
  redWhen := "ruleset missing, ineffective, bypassed, stale or different from reviewed policy"
  upstream := "evidence, cutover, policy, evaluation"
  release := "v1"
  edges := #[{
    id := "tag_ruleset", fromPats := #["evidence", "cutover", "policy", "evaluation"], toPat := "release:v1"
    check := "tag_ruleset", status := .built, order := 910 }]
  routes := #[{
    check := "tag_ruleset", clean := "testdata/chain/B-05/clean", plant := "testdata/chain/B-05/plant-creation"
    target := "release:v1", key := "rule_missing:public-tags:creation" }]
  plants := extraPlants
  inputs := #["--evidence:rulesets", "--evidence:cutover/CUTOVER.toml", "--policy:public-tags.json", "--policy:REVIEWED.tsv", "--policy:TAG-POLICY.toml", "--at"]
  causes := #["unreviewed", "not_enforced", "scope_partial", "rule_missing", "bypass", "policy_differs", "not_effective", "out_of_order", "stale"]
  cores := #[("tag_ruleset", .global core)]
}
end V1.Controls.B05

/-! ## Adapter -/
-- File-tier adapter is generated from control.cores by All.allChecks.
