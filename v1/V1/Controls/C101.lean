import V1.Controls.B05

namespace V1.Controls.C101
open V1 V1.Chain V1.Controls B05

/-! ## Core -/

structure Grant where
  id : String
  actor : String
  action : String
  resource : String
  payload : String
  items : Array String
  uses : Nat
  fromTime : Instant
  untilTime : Instant
  standing : Bool
  requiresEvidence : String
  deriving Inhabited

structure Write where
  line : String
  atTime : Instant
  actor : String
  action : String
  resource : String
  payload : String
  grant : String
  state : String
  evidence : Array String
  deriving Inhabited

def actions : Array String := #["push", "tag", "pr-open", "issue-close", "issue-unlabel", "issue-comment", "label", "close", "ruleset", "setting", "board-card"]

def strings (a : String) (d : Base.Value) (k : String) (optional : Bool := false) : Except Finding (Array String) := do
  let xs ← match valField? d k with
    | none => if optional then pure #[] else throw (inputMalformed a s!"missing {k}")
    | some v =>
      let some xs := valList? v | throw (inputMalformed a s!"{k} must be an array")
      let some ss := xs.mapM valStr? | throw (inputMalformed a s!"{k} must hold strings")
      pure ss
  if xs.any String.isEmpty || xs.size != xs.toList.eraseDups.length then throw (inputMalformed a s!"empty or duplicate {k}")
  return xs

def grants (txt : String) : Except Finding (Array Grant) := do
  let a := "evidence/process/public-grants.toml"
  let doc ← toml a txt
  let some rows := valField? doc "grant" >>= valList? | throw (inputMalformed a "missing grant array")
  let mut result : Array Grant := #[]
  for row in rows do
    let req := fun k => match valFieldStr? row k with
      | some v => if v.isEmpty then .error (inputMalformed a s!"empty {k}") else .ok v
      | none => .error (inputMalformed a s!"missing {k}")
    let id ← req "id"
    let actor ← req "actor"
    let action ← req "action"
    let resource ← req "resource"
    let payload ← req "payload_sha256"
    if !id.startsWith "R" || id.any Char.isWhitespace || id.contains ':' || result.any (·.id == id) ||
        !actions.contains action || !isHexLower64 payload then throw (inputMalformed a "invalid grant identity/action/digest")
    let fromTime ← instant a (← req "from")
    let untilTime ← instant a (← req "until")
    if !fromTime.le untilTime then throw (inputMalformed a "grant window is reversed")
    let items ← strings a row "items" true
    let uses ← match valField? row "uses" with
      | none => pure 1
      | some (.int n) => if n > 0 then pure n.toNat else throw (inputMalformed a "uses must be positive")
      | _ => throw (inputMalformed a "uses must be integer")
    let standing ← match valField? row "standing" with
      | none => pure false
      | some (.bool b) => pure b
      | _ => throw (inputMalformed a "standing must be boolean")
    if standing && (id != "R225.1" || action != "board-card" || resource != "project:1") then
      throw (inputMalformed a "only R225.1 on Project 1 can be standing")
    let requiresEvidence ← match valField? row "requires_evidence" with
      | none => pure ""
      | some (.str s) => pure (Base.text s)
      | _ => throw (inputMalformed a "requires_evidence must be a string")
    result := result.push { id, actor, action, resource, payload, items, uses, fromTime, untilTime, standing, requiresEvidence }
  return result

def parseWrite (anchor line : String) : Except Finding Write := do
  let j ← json anchor line
  if !object j then throw (inputMalformed anchor "write must be an object")
  let atTime ← instant anchor (← requiredStr anchor j "at")
  let actor ← requiredStr anchor j "actor"
  let action ← requiredStr anchor j "action"
  let resource ← requiredStr anchor j "resource"
  let payload ← requiredStr anchor j "payload_sha256"
  let some grant := str j "grant" | throw (inputMalformed anchor "grant must be a string, empty for an unapproved write")
  let state ← requiredStr anchor j "state"
  if !actions.contains action || !isHexLower64 payload || !(#["requested", "done"].contains state) then
    throw (inputMalformed anchor "invalid action, payload digest or state")
  let evidence ← match field j "evidence" with
    | none => pure #[]
    | some (.arr xs) =>
      let some es := xs.mapM (·.getStr?.toOption) | throw (inputMalformed anchor "evidence must hold strings")
      if es.any String.isEmpty then throw (inputMalformed anchor "empty evidence reference")
      pure es
    | some (.str s) => if s.isEmpty then pure #[] else pure #[s]
    | _ => throw (inputMalformed anchor "invalid evidence references")
  return { line, atTime, actor, action, resource, payload, grant, state, evidence }

def writes (txt : String) : Except Finding (Array Write) := do
  -- Explicit exception in C-101: a present, zero-byte log is a legitimate no-write history.
  if txt.isEmpty then return #[]
  let mut lines := (txt.replace "\r\n" "\n").splitOn "\n"
  if lines.getLast? == some "" then lines := lines.dropLast
  lines.toArray.mapM (parseWrite "evidence/process/public-writes.jsonl")

def index (txt : String) : Except Finding (Array (String × String)) := do
  let a := "evidence/process/rulings-index.tsv"
  let lines := splitNonEmptyLines txt
  if lines[0]? != some "id\tstatus" then throw (inputMalformed a "bad rulings header")
  if lines.size < 2 then throw (inputEmpty a "no ruling rows")
  let mut rows := #[]
  for line in lines.toList.drop 1 do
    match line.splitOn "\t" with
    | [id, status] =>
      if id.isEmpty || !id.startsWith "R" || id.any Char.isWhitespace || id.contains ':' || rows.any (·.1 == id) ||
          !(#["in-force", "withdrawn", "superseded", "retired"].contains status) then throw (inputMalformed a "invalid ruling row")
      rows := rows.push (id, status)
    | _ => throw (inputMalformed a "invalid ruling row")
  return rows

def closings (txt : String) : Except Finding (Array String) := do
  let a := "evidence/process/r256-closings.tsv"
  let lines := splitNonEmptyLines txt
  if lines[0]? != some "resource" then throw (inputMalformed a "expected resource column (full repository and issue id)")
  if lines.size < 2 then throw (inputEmpty a "required closing roster is empty")
  let mut rows := #[]
  for line in lines.toList.drop 1 do
    let pieces := line.splitOn "#"
    if pieces.length != 2 || !(pieces.headD "").contains '/' ||
        !(pieces.getLast!).toList.all Char.isDigit || (pieces.getLast!).isEmpty || rows.contains line then
      throw (inputMalformed a "invalid or duplicate closing resource")
    rows := rows.push line
  return rows

/-- All comparisons use resource identities and payload bytes' digests, never a row number or batch size. -/
def issueAnchor (resource : String) : String := hashAnchor ((resource.splitOn "#").getLast!)

def checkWrites (gs : Array Grant) (ws : Array Write) (ri : Array (String × String))
    (r256 : Array String) : Array Finding := Id.run do
  let mut fs := #[]
  for w in ws do
    let wa := hashAnchor w.line
    let g? := gs.find? (·.id == w.grant)
    if w.grant.isEmpty || g?.isNone then
      fs := fs.push (fail "no_grant" [wa])
      if (w.action == "issue-close" || w.action == "close") && r256.contains w.resource then fs := fs.push (fail "unapproved_closing" [issueAnchor w.resource])
      continue
    let g := g?.get!
    if !ri.any (fun (id, status) => id == g.id && status == "in-force") then fs := fs.push (fail "withdrawn" [g.id])
    if w.actor != g.actor then fs := fs.push (fail "mismatch" [wa, "actor"])
    if w.action != g.action then fs := fs.push (fail "mismatch" [wa, "action"])
    if w.payload != g.payload then fs := fs.push (fail "mismatch" [wa, hashAnchor "payload_sha256"] "payload_sha256 differs")
    let card := String.ofList (w.resource.toList.drop "project:1/card:".length)
    let boardScope := g.standing && g.action == "board-card" && g.resource == "project:1" &&
      w.action == "board-card" && w.resource.startsWith "project:1/card:" &&
      !card.isEmpty && card.toList.all (fun c => c.isAlphanum || c == '_' || c == '-')
    if g.resource != w.resource && !boardScope && g.items.isEmpty then fs := fs.push (fail "mismatch" [wa, "resource"])
    if !g.items.isEmpty && !g.items.contains w.resource then fs := fs.push (fail "out_of_batch" [wa])
    if !g.fromTime.le w.atTime || !w.atTime.le g.untilTime then fs := fs.push (fail "outside_window" [wa])
    if g.standing && !boardScope then fs := fs.push (fail "scope_reuse" [wa])
    if (w.action == "issue-close" || w.action == "close") && r256.contains w.resource &&
        !(g.resource == w.resource || g.items.contains w.resource) then fs := fs.push (fail "unapproved_closing" [issueAnchor w.resource])
    if !g.requiresEvidence.isEmpty && !w.evidence.contains g.requiresEvidence then fs := fs.push (fail "evidence_first" [wa])
  for g in gs do
    let count := (ws.filter (fun w => w.grant == g.id && w.state == "done")).size
    if !g.standing && count > g.uses then fs := fs.push (fail "uses_exceeded" [g.id])
  return fs

structure Packet where
  gs : Array Grant
  ws : Array Write
  ri : Array (String × String)
  roster : Array String

/-- A missing history is red; only an existing, parseable empty history gets the explicit exception. -/
def load (inp : CoreIn) : CheckM Packet := do
  let gs ← parsed (grants (← evidence inp "process/public-grants.toml"))
  let some root := inp.evidence? | throw (inputMissing "--evidence" "pass --evidence DIR")
  let txt ← ExceptT.mk (readAt root "process/public-writes.jsonl" "evidence/process/public-writes.jsonl" true)
  let ws ← parsed (writes txt)
  let ri ← parsed (index (← evidence inp "process/rulings-index.tsv"))
  let roster ← parsed (closings (← evidence inp "process/r256-closings.tsv"))
  return { gs, ws, ri, roster }

def core (inp : CoreIn) : IO CoreOut := do
  match ← (load inp).run with
  | .error f => return CoreOut.ofFindings #[f]
  | .ok p => return CoreOut.ofFindings (checkWrites p.gs p.ws p.ri p.roster)

/-- Read-only precondition API for one proposed request; callers dispatch only after inspecting the result.
    The frozen CLI has no --request option; no sender or permission is implemented here. -/
def checkRequest (inp : CoreIn) (requestFile : System.FilePath) : IO CoreOut := do
  let result : CheckM (Array Finding) := do
    let p ← load inp
    let parent := requestFile.parent.getD "."
    let some filename := requestFile.fileName | throw (inputMalformed "--request" "request must name a file")
    let txt ← ExceptT.mk (readAt parent filename "--request")
    let w ← parsed (parseWrite "--request" (trimStr txt))
    if w.state != "requested" then throw (inputMalformed "--request" "precondition requires state requested")
    let mut fs := checkWrites p.gs (p.ws.push w) p.ri p.roster
    if let some g := p.gs.find? (·.id == w.grant) then
      if !g.standing && (p.ws.filter (fun old => old.grant == g.id && old.state == "done")).size >= g.uses then
        fs := fs.push (fail "uses_exceeded" [g.id])
    return fs
  match ← result.run with
  | .error f => return CoreOut.ofFindings #[f]
  | .ok fs => return CoreOut.ofFindings fs


def extraPlants : Array PlantDecl := #[
    { check := "public_write_authority", fixture := "testdata/chain/C-101/plant-ruling-schema", target := "release:v1", key := "input_malformed:evidence/process/public-grants.toml" },
    { check := "public_write_authority", fixture := "testdata/chain/C-101/plant-board-resource", target := "release:v1", key := "scope_reuse:h00e106c29289" },
    { check := "public_write_authority", fixture := "testdata/chain/C-101/plant-r256-batch", target := "release:v1", key := "unapproved_closing:h290a0b92873b" },
    { check := "public_write_authority", fixture := "testdata/chain/C-101/plant-edited-comment", target := "release:v1", key := "mismatch:h8f8833e06f51:h1b0fc57aad32" },
    { check := "public_write_authority", fixture := "testdata/chain/C-101/plant-unrelated", target := "release:v1", key := "no_grant:h5d997d666cfa" },
    { check := "public_write_authority", fixture := "testdata/chain/C-101/plant-uses", target := "release:v1", key := "uses_exceeded:R239.1" },
    { check := "public_write_authority", fixture := "testdata/chain/C-101/plant-expired", target := "release:v1", key := "outside_window:h97311e0399b7" },
    { check := "public_write_authority", fixture := "testdata/chain/C-101/plant-withdrawn", target := "release:v1", key := "withdrawn:R239.1" },
    { check := "public_write_authority", fixture := "testdata/chain/C-101/plant-evidence-first", target := "release:v1", key := "evidence_first:h3dfd561fad8a" },
    { check := "public_write_authority", fixture := "testdata/chain/C-101/plant-reorder", target := "release:v1", key := "withdrawn:R239.1" },
    { check := "public_write_authority", fixture := "testdata/chain/C-101/plant-missing-log", target := "release:v1", key := "input_missing:evidence/process/public-writes.jsonl" },
    { check := "public_write_authority", fixture := "testdata/chain/C-101/plant-malformed", target := "release:v1", key := "input_malformed:evidence/process/public-writes.jsonl" },
    { check := "public_write_authority", fixture := "testdata/chain/C-101/plant-empty-roster", target := "release:v1", key := "input_empty:evidence/process/r256-closings.tsv" },
    { check := "public_write_authority", fixture := "testdata/chain/C-101/plant-unreadable", target := "release:v1", key := "input_unreadable:evidence/process/public-writes.jsonl" }
]

def control : Control := {
  id := "C-101"
  family := "process"
  scope := "process"
  control := "Every public write binds exactly to a current owner act"
  redWhen := "grant mismatch, expired or exhausted grant, scope reuse or missing prerequisite evidence"
  upstream := "process"
  release := "v1"
  edges := #[{
    id := "public_write_authority"
    fromPats := #["process"]
    toPat := "release:v1"
    check := "public_write_authority"
    status := .built
    order := 940
  }]
  routes := #[{
    check := "public_write_authority"
    clean := "testdata/chain/C-101/clean"
    plant := "testdata/chain/C-101/plant-board-for-issue"
    target := "release:v1"
    key := "scope_reuse:h79d41dfd6b64"
  }]
  plants := extraPlants
  inputs := #["--evidence:process/public-grants.toml", "--evidence:process/public-writes.jsonl", "--evidence:process/rulings-index.tsv", "--evidence:process/r256-closings.tsv"]
  causes := #["no_grant", "mismatch", "out_of_batch", "uses_exceeded", "outside_window", "scope_reuse", "unapproved_closing", "evidence_first", "withdrawn"]
  cores := #[("public_write_authority", .global core)]
}
end V1.Controls.C101

/-! ## Adapter -/
-- File-tier adapter generated by All.allChecks; checkRequest is the read-only one-request API.
