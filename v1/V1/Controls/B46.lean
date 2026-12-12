import V1.Controls.B45
namespace V1.Controls.B46
open V1 V1.Chain V1.Controls V1.Controls.B45
/-! ## Core -/

structure InputIdentity where
  heath : String
  evidence : String
  policy : String
  evalAt : String
  release : String
  checker : String
  deriving BEq, Inhabited

def parseIdentity (anchor : String) (v : Base.Value) : Except Finding InputIdentity := do
  let values ← #["heath", "evidence", "policy", "at", "release", "checker"].mapM (str anchor v)
  for i in #[0, 1, 2, 5] do
    if values[i]! != "absent" && !isHexLower64 values[i]! then throw (inputMalformed anchor "invalid input identity")
  if !isHexLower64 values[5]! then throw (inputMalformed anchor "checker digest required")
  if values[3]! != "absent" && (parseRfc3339 values[3]!).isNone then throw (inputMalformed anchor "invalid evaluation time")
  return { heath := values[0]!, evidence := values[1]!, policy := values[2]!, evalAt := values[3]!, release := values[4]!, checker := values[5]! }

structure ReportNode where
  node : String
  green : Bool
  cause : String
  sha : String
  deriving Inhabited

structure Report where
  tree : String
  links : String
  inputs : InputIdentity
  nodes : Array ReportNode
  deriving Inhabited

def parseReport (anchor : String) (txt : String) (expected : Array String) : Except Finding Report := do
  let v ← (parseJsonStr txt).mapError (fun _ => inputMalformed anchor "invalid report JSON")
  if (← str anchor v "schema") != "stoicheia.chain-report/1" then throw (inputMalformed anchor "wrong report schema")
  let tree ← field anchor v "tree_sha256" >>= digest anchor
  let links ← field anchor v "links_sha256" >>= digest anchor
  let inputs ← field anchor v "effective_inputs" >>= parseIdentity anchor
  let rows ← field anchor v "nodes" >>= array anchor
  let mut nodes : Array ReportNode := #[]
  for row in rows do
    let node ← str anchor row "node"
    let green ← field anchor row "green" >>= boolean anchor
    let some cause := valFieldStr? row "cause" | throw (inputMalformed anchor "missing cause")
    if !green && cause.isEmpty then throw (inputMalformed anchor "red report node lacks cause")
    let sha ← field anchor row "digest" >>= digest anchor
    nodes := nodes.push { node, green, cause, sha }
  if !sameSet (nodes.map (·.node)) expected then throw (inputMalformed anchor "report node set is incomplete, duplicate or invented")
  return { tree, links, inputs, nodes }

/-- Inventories are independent evidence, content pinned by the event and bound to its tree. -/
def inventory (inp : CoreIn) (reference tree : String) : IO (Except Finding (Array BookIUnit)) := do
  let s ← packetRef inp reference
  return s >>= fun txt => do
    let v ← (parseJsonStr txt).mapError (fun _ => inputMalformed "evidence/process/inventory" "invalid inventory")
    if (← str "evidence/process/inventory" v "tree_sha256") != tree then
      throw (inputMalformed "evidence/process/inventory" "inventory bound to different tree")
    let rows ← field "evidence/process/inventory" v "units" >>= array "evidence/process/inventory"
    let mut us : Array BookIUnit := #[]
    for r in rows do
      let num ← field "evidence/process/inventory" r "num" >>= natural "evidence/process/inventory"
      let short ← str "evidence/process/inventory" r "short"
      if num == 0 || short != s!"I.{num}" || us.any (fun u => u.short == short) then
        throw (inputMalformed "evidence/process/inventory" "invalid or duplicate unit")
      us := us.push { num, short, json := .dict #[] }
    if us.isEmpty then throw (inputEmpty "evidence/process/inventory" "empty unit inventory")
    return us

def core (inp : CoreIn) : IO CoreOut := do
  let changes ← match ← loadRows inp "process/CHANGES.jsonl" with | .error f => return CoreOut.ofFindings #[f] | .ok x => pure x
  let impacts ← match ← loadRows inp "process/IMPACT.jsonl" true with | .error f => return CoreOut.ofFindings #[f] | .ok x => pure x
  let (specs, mapTxt) ← if inp.fixtureMode then do
    let mapRel := ".v1-inputs/checker/chain/LINKS.toml"
    let mapTxt ← match ← fileText inp.tree "checker/chain/LINKS.toml" mapRel with
      | .error f => return CoreOut.ofFindings #[f] | .ok s => pure s
    let specs ← match ← parseLinksToml (inp.tree / mapRel) with
      | .error _ => return CoreOut.ofFindings #[inputMalformed "checker/chain/LINKS.toml" "invalid map"] | .ok s => pure s
    pure (specs, mapTxt)
  else do
    let some root ← checkerInstallRoot? | return CoreOut.ofFindings #[inputMissing "checker/install" "installation unavailable"]
    let specs ← match ← parseLinksToml (root / "chain/LINKS.toml") with
      | .error _ => return CoreOut.ofFindings #[inputMalformed "checker/chain/LINKS.toml" "invalid map"] | .ok s => pure s
    let mapTxt ← match ← readInstalled "chain/LINKS.toml" with | .error f => return CoreOut.ofFindings #[f] | .ok s => pure s
    pure (specs, mapTxt)
  let mapSha := Base.Sha256.digest mapTxt.toUTF8
  let mut fs := #[]
  let mut seen := #[]
  for event in changes do
    let parsed := do
      let a := "evidence/process/CHANGES.jsonl"
      let id ← str a event "id"
      let eventAt ← str a event "at"
      if (parseRfc3339 eventAt).isNone then throw (inputMalformed a "invalid change time")
      let bt ← field a event "base_tree_sha256" >>= digest a
      let ht ← field a event "head_tree_sha256" >>= digest a
      let bi ← field a event "base_inputs" >>= parseIdentity a
      let hi ← field a event "head_inputs" >>= parseIdentity a
      let bu ← str a event "base_inventory"
      let hu ← str a event "head_inventory"
      return (id, bt, ht, bi, hi, bu, hu)
    let (id, bt, ht, bi, hi, bu, hu) ← match parsed with | .error f => return CoreOut.ofFindings #[f] | .ok x => pure x
    if seen.contains id then return CoreOut.ofFindings #[inputMalformed "evidence/process/CHANGES.jsonl" "duplicate event"]
    seen := seen.push id
    let ca := identityAnchor id
    let rows := impacts.filter (fun r => valFieldStr? r "change" == some id)
    if rows.size != 1 then fs := fs.push (failure "no_impact" [ca]); continue
    let row := rows[0]!
    let a := "evidence/process/IMPACT.jsonl"
    if valFieldStr? row "kind" != some "measured" || (valField? row "predicted").isSome then
      fs := fs.push (failure "predicted" [ca])
    let usBase ← match ← inventory inp bu bt with | .error f => return CoreOut.ofFindings #[f] | .ok x => pure x
    let usHead ← match ← inventory inp hu ht with | .error f => return CoreOut.ofFindings #[f] | .ok x => pure x
    let bg ← match expandGraphWith #[] specs usBase with | .error _ => return CoreOut.ofFindings #[inputMalformed a "base map expansion refused"] | .ok g => pure g
    let hg ← match expandGraphWith #[] specs usHead with | .error _ => return CoreOut.ofFindings #[inputMalformed a "head map expansion refused"] | .ok g => pure g
    let parsedRefs := do
      let ev ← field a row "evidence"
      return (← str a ev "base", ← str a ev "head")
    let (br, hr) ← match parsedRefs with | .error f => return CoreOut.ofFindings #[f] | .ok x => pure x
    let btxt ← packetRef inp br
    let htxt ← packetRef inp hr
    let (.ok btext, .ok htext) := (btxt, htxt) | fs := fs.push (failure "evidence_missing" [ca]); continue
    let bp := "evidence/" ++ (br.splitOn "=").headD "report"
    let hp := "evidence/" ++ (hr.splitOn "=").headD "report"
    let base ← match parseReport bp btext bg.1 with | .error f => return CoreOut.ofFindings #[f] | .ok x => pure x
    let head ← match parseReport hp htext hg.1 with | .error f => return CoreOut.ofFindings #[f] | .ok x => pure x
    if base.tree != bt || head.tree != ht then fs := fs.push (failure "evidence_unbound" [ca])
    if base.inputs != bi then fs := fs.push (failure "base_packet_unbound" [hashAnchor id])
    if head.inputs != hi then fs := fs.push (failure "head_packet_unbound" [hashAnchor id])
    if base.links != mapSha || head.links != mapSha then fs := fs.push (failure "map_differs" [ca])
    let actualTouched := (head.nodes.filter (fun n => !(base.nodes.find? (·.node == n.node)).any (·.sha == n.sha)) |>.map (·.node)) ++
      (base.nodes.filter (fun n => !head.nodes.any (·.node == n.node)) |>.map (·.node))
    let actualRed := head.nodes.filter (fun n => !n.green && (base.nodes.find? (·.node == n.node)).any (·.green))
    let actualGreen := head.nodes.filter (fun n => n.green && (base.nodes.find? (·.node == n.node)).any (!·.green)) |>.map (·.node)
    let parsedRow := do
      let touched ← strs a row "touched"
      let scope ← strs a row "scope"
      let green ← strs a row "turned_green"
      let red ← field a row "turned_red" >>= array a
      let mut claimedRed := #[]
      for r in red do
        let pair ← strings a r
        if pair.size != 2 then throw (inputMalformed a "invalid red transition")
        claimedRed := claimedRed.push (pair[0]!, pair[1]!)
      let counts ← field a row "counts"
      let plus ← field a counts "plus_red" >>= natural a
      let minus ← field a counts "minus_red" >>= natural a
      let metrics ← field a row "metrics" >>= array a
      return (touched, scope, green, claimedRed, plus, minus, metrics)
    let (touched, scope, green, red, plus, minus, metrics) ← match parsedRow with | .error f => return CoreOut.ofFindings #[f] | .ok x => pure x
    let possible := bg.1 ++ hg.1
    if red.any (fun r => !possible.contains r.1) || green.any (fun n => !possible.contains n) ||
        (red.map (·.1)).toList.eraseDups.length != red.size || green.toList.eraseDups.length != green.size then
      return CoreOut.ofFindings #[inputMalformed a "invalid or duplicate transition node"]
    if !sameSet touched actualTouched then fs := fs.push (failure "touched_differs" [ca])
    let actualScope := closure (hg.2.map fun e => (e.fromNodes, e.toNode)) actualTouched
    if !sameSet scope actualScope then fs := fs.push (failure "scope_differs" [ca])
    if plus != actualRed.size || minus != actualGreen.size then fs := fs.push (failure "counts_differ" [ca])
    for n in hg.1 do
      if (red.filter (·.1 == n)).toList != (actualRed.filter (·.node == n) |>.map fun x => (x.node, x.cause)).toList ||
          green.contains n != actualGreen.contains n then fs := fs.push (failure "transition_differs" [ca, hashAnchor n])
    for n in actualRed do
      if !actualScope.contains n.node then fs := fs.push (failure "out_of_scope" [ca, hashAnchor n.node])
    for metric in metrics do
      let name ← match str a metric "name" with
        | .error f => return CoreOut.ofFindings #[f]
        | .ok name => pure name
      if (str a metric "unit").toOption.isNone || (valField? metric "value").isNone then fs := fs.push (failure "metric_incomplete" [ca, identityAnchor name])
      match valFieldStr? metric "evidence" with
      | none => fs := fs.push (failure "metric_incomplete" [ca, identityAnchor name])
      | some ref => if (← packetRef inp ref).toOption.isNone then fs := fs.push (failure "metric_incomplete" [ca, identityAnchor name])
  if impacts.any (fun r => !(valFieldStr? r "change").any seen.contains) then
    fs := fs.push (inputMalformed "evidence/process/IMPACT.jsonl" "impact names unknown change")
  return CoreOut.ofFindings fs

def control : Control := metadata "B-46" "change_impact" 1110 #["checker", "process"] "process-ok"
  #["no_impact", "predicted", "evidence_missing", "evidence_unbound", "base_packet_unbound", "head_packet_unbound", "map_differs", "touched_differs", "scope_differs", "transition_differs", "counts_differ", "out_of_scope", "metric_incomplete"]
  ("no_impact:" ++ hashAnchor "c-1")
  #[("predicted", "predicted:" ++ hashAnchor "c-1"), ("counts", "counts_differ:" ++ hashAnchor "c-1"),
    ("packet", "base_packet_unbound:" ++ hashAnchor "c-1"), ("third-packet", "base_packet_unbound:" ++ hashAnchor "c-1"),
    ("vacuous", "input_malformed:evidence/process/base.json"), ("partial", "input_malformed:evidence/process/base.json"),
    ("identity", "input_malformed:evidence/process/CHANGES.jsonl"), ("missing", "input_missing:evidence/process/CHANGES.jsonl"),
    ("empty", "input_empty:evidence/process/CHANGES.jsonl"), ("malformed", "input_malformed:evidence/process/CHANGES.jsonl"),
    ("unreadable", "input_unreadable:evidence/process/CHANGES.jsonl"), ("reordered", "counts_differ:" ++ hashAnchor "c-1")]
  #["--evidence:process/", "checker/chain/LINKS.toml"] core
  "Reports must cover the complete independently pinned inventory and bind each side's packet/evaluation identity."
end V1.Controls.B46
/-! ## Adapter -/
-- Tier file; no manual binding.
