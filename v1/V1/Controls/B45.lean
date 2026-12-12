import V1.Controls.Core
import V1.Controls.Adapt

namespace V1.Controls.B45
open V1 V1.Chain V1.Controls

/-! ## Core -/

-- Batch-local helpers shared by W08, recorded for integration in NOTES.md.
def failure (cause : String) (anchors : List String := []) (msg : String := "") : Finding :=
  { key := mkKey cause anchors, msg := if msg.isEmpty then cause else msg }

def identityAnchor (s : String) : String :=
  if (anchorForm? s).isSome && !isUnitId s then s else hashAnchor s

def sameSet (a b : Array String) : Bool :=
  a.size == b.size && (a.toList.eraseDups.length == a.size) && a.all b.contains

def relative (s : String) : Bool :=
  !s.isEmpty && !(System.FilePath.mk s).isAbsolute && !s.contains '\\' &&
  (s.splitOn "/").all (fun c => !c.isEmpty && c != "." && c != "..")

/-- Reject every symlink component below the root before opening a packet or installed file. The root itself may be
    reached through an alias (`/tmp`, `/var/folders`, a linked home): the read starts from its real path, as the frozen
    resolver digests it and `Core.readOutside` reads it (S5 review B-45 F3; it refused any linked root component). -/
def fileText (root : System.FilePath) (anchor rel : String) (allowEmpty : Bool := false) : IO (Except Finding String) := do
  if !relative rel then return .error (inputMalformed anchor "noncanonical relative input")
  try
    let mut p ← IO.FS.realPath root
    for c in rel.splitOn "/" do
      p := p / c
      let m ← p.symlinkMetadata
      if m.type == .symlink || m.type == .other then
        return .error (inputUnreadable anchor "symlink or special input")
    if !(← isRegularFile p) then return .error (inputUnreadable anchor "input is not a regular file")
    match ← readUtf8File p with
    | .error _ => return .error (inputUnreadable anchor "input is unreadable or not UTF-8")
    | .ok s =>
      if s.isEmpty && !allowEmpty then return .error (inputEmpty anchor "empty input")
      return .ok s
  catch e =>
    if containsSub e.toString.toLower "permission" || containsSub e.toString.toLower "denied" then
      return .error (inputUnreadable anchor "input access refused")
    return .error (inputMissing anchor "missing input")

def readPacket (inp : CoreIn) (policy : Bool) (rel : String) (allowEmpty : Bool := false) : IO (Except Finding String) := do
  let label := if policy then "policy" else "evidence"
  let some root := if policy then inp.policy? else inp.evidence?
    | return .error (inputMissing ("--" ++ label) "required outside packet absent")
  fileText root (label ++ "/" ++ rel) rel allowEmpty

def readInstalled (rel : String) : IO (Except Finding String) := do
  let some root ← checkerInstallRoot? | return .error (inputMissing "checker/install" "cannot locate installed checker from executable")
  fileText root ("checker/" ++ rel) rel

def toml (anchor text : String) : Except Finding Base.Value :=
  (parseTomlStr text).mapError (fun _ => inputMalformed anchor "invalid TOML")

def field (anchor : String) (v : Base.Value) (k : String) : Except Finding Base.Value :=
  match valField? v k with | some x => .ok x | none => .error (inputMalformed anchor s!"missing field {k}")

def string (anchor : String) (v : Base.Value) : Except Finding String := do
  let some s := valStr? v | throw (inputMalformed anchor "expected string")
  if (trimStr s).isEmpty then throw (inputMalformed anchor "empty string")
  return s

def str (anchor : String) (v : Base.Value) (k : String) : Except Finding String :=
  field anchor v k >>= string anchor

def array (anchor : String) (v : Base.Value) : Except Finding (Array Base.Value) :=
  match valList? v with | some x => .ok x | none => .error (inputMalformed anchor "expected array")

def strings (anchor : String) (v : Base.Value) : Except Finding (Array String) := do
  (← array anchor v).mapM (string anchor)

def strs (anchor : String) (v : Base.Value) (k : String) : Except Finding (Array String) :=
  field anchor v k >>= strings anchor

def boolean (anchor : String) : Base.Value → Except Finding Bool
  | .bool b => .ok b
  | _ => .error (inputMalformed anchor "expected boolean")

def natural (anchor : String) : Base.Value → Except Finding Nat
  | .int n => if n >= 0 then .ok n.toNat else .error (inputMalformed anchor "negative count")
  | _ => .error (inputMalformed anchor "expected integer")

def digest (anchor : String) (v : Base.Value) : Except Finding String := do
  let s ← string anchor v
  if !isHexLower64 s then throw (inputMalformed anchor "expected SHA-256")
  return s

def jsonRows (anchor text : String) (allowEmpty : Bool := false) : Except Finding (Array Base.Value) := do
  if text.isEmpty && allowEmpty then return #[]
  let lines := text.replace "\r\n" "\n" |>.splitOn "\n"
  let lines := if lines.getLast! == "" then lines.dropLast else lines
  if lines.isEmpty then throw (inputEmpty anchor "no rows")
  let mut out := #[]
  for line in lines do
    let v ← (parseJsonStr line).mapError (fun _ => inputMalformed anchor "invalid JSON line")
    if (valDict? v).isNone then throw (inputMalformed anchor "expected JSON object")
    out := out.push v
  return out

def loadRows (inp : CoreIn) (rel : String) (allowEmpty : Bool := false) : IO (Except Finding (Array Base.Value)) := do
  return (← readPacket inp false rel allowEmpty) >>= fun s => jsonRows ("evidence/" ++ rel) s allowEmpty

def tsv (anchor text : String) (header : Array String) (allowEmpty : Bool := false) : Except Finding (Array (Array String)) := do
  let lines := (text.replace "\r\n" "\n").splitOn "\n"
  let lines := if lines.getLast! == "" then lines.dropLast else lines
  if lines.headD "" != String.intercalate "\t" header.toList then
    throw (inputMalformed anchor "TSV header differs")
  let mut rows := #[]
  for l in lines.drop 1 do
    let r := (l.splitOn "\t").toArray
    if r.size != header.size || r.any String.isEmpty then throw (inputMalformed anchor "invalid TSV row")
    rows := rows.push r
  if rows.isEmpty && !allowEmpty then throw (inputEmpty anchor "no TSV rows")
  return rows

def packetRef (inp : CoreIn) (ref : String) (sep : String := "=") : IO (Except Finding String) := do
  let [rel, sha] := ref.splitOn sep | return .error (inputMalformed "evidence/reference" "invalid evidence reference")
  if !relative rel || !rel.startsWith "process/" || !isHexLower64 sha then
    return .error (inputMalformed "evidence/reference" "evidence references must be canonical process/ paths with a SHA-256")
  let s ← readPacket inp false rel true
  return s >>= fun txt => if Base.Sha256.digest txt.toUTF8 == sha then .ok txt
    else .error (inputMalformed ("evidence/" ++ rel) "evidence digest mismatch")

def closure (pairs : Array (Array String × String)) (starts : Array String) : Array String := Id.run do
  let mut seen := starts.toList.eraseDups.toArray
  for _ in [:pairs.size + 1] do
    let before := seen.size
    for (parents, target) in pairs do
      if parents.any seen.contains && !seen.contains target then seen := seen.push target
    if seen.size == before then break
  return seen

def metadata (id check : String) (order : Nat) (froms : Array String) (target : String)
    (causes : Array String) (key : String) (plants : Array (String × String)) (inputs : Array String)
    (core : CoreIn → IO CoreOut) (note : String := "") : Control := {
  id, family := "process", scope := "global", control := check, redWhen := "the recorded executable obligation is not proved",
  upstream := String.intercalate ", " froms.toList, release := "v1", note,
  edges := #[{ id := check, fromPats := froms, toPat := target, check, status := .built, order, note }],
  routes := #[{ check, clean := s!"testdata/chain/{id}/clean", plant := s!"testdata/chain/{id}/plant-main", target, key }],
  plants := plants.map (fun (p, k) => { check, fixture := s!"testdata/chain/{id}/plant-{p}", target, key := k }),
  inputs, causes, cores := #[(check, .global core)] }

/-- The default evaluator may be replaced by a deliberately faulty evaluator in TestsW08.
    S5 review B-45 F1: production reads the installed map located only through `IO.appPath` (`checkerInstallRoot?`);
    fixture mode reads the fixture's frozen `.v1-inputs/checker/chain/LINKS.toml` from `inp.tree`, so every path
    component below `inp.tree` (including `.v1-inputs` and `checker`) is checked by `fileText` for symlinks and FIFOs,
    and a fixture never reads the candidate's own `v1/`. -/
def checkWith (inp : CoreIn) (eval := evaluateGraph) : IO CoreOut := do
  let mapRel := if inp.fixtureMode then ".v1-inputs/checker/chain/LINKS.toml" else "chain/LINKS.toml"
  let root ← if inp.fixtureMode then pure inp.tree else do
    let some root ← checkerInstallRoot?
      | return CoreOut.ofFindings #[inputMissing "checker/install" "cannot locate installed checker from executable"]
    pure root
  let mapText ← match ← fileText root "checker/chain/LINKS.toml" mapRel with
    | .error f => return CoreOut.ofFindings #[f] | .ok s => pure s
  let specs ← match ← parseLinksToml (root / mapRel) with
    | .error _ => return CoreOut.ofFindings #[inputMalformed "checker/chain/LINKS.toml" "invalid shipped map"]
    | .ok s => pure s
  if mapText.isEmpty then return CoreOut.ofFindings #[inputEmpty "checker/chain/LINKS.toml" "empty map"]
  let contracts := specs.map fun s => { id := s.id, reqFromPats := s.fromPats, toPat := s.toPat, check := s.check, isDeferred := s.status == .missing : RequiredEdgeContract }
  let (nodes, edges) ← match expandGraphWith contracts specs inp.units with
    | .error e => return CoreOut.ofFindings #[failure "map_rejected" [hashAnchor e] e]
    | .ok g => pure g
  let rows ← match (← readPacket inp true "affected.toml") >>= toml "policy/affected.toml" with
    | .error f => return CoreOut.ofFindings #[f]
    | .ok v => match field "policy/affected.toml" v "case" >>= array "policy/affected.toml" with
      | .error f => return CoreOut.ofFindings #[f]
      | .ok rs => pure rs
  if rows.isEmpty then return CoreOut.ofFindings #[inputEmpty "policy/affected.toml" "no independent cases"]
  -- A hard finite work budget also bounds hostile policy tables without consulting a clock.
  if rows.size > 20000 || edges.size > 20000 || rows.size * edges.size > 10000000 then
    return CoreOut.ofTimeout "engine_semantics" "mutation budget exceeded"
  let mut fs := #[]
  let passResults := edges.foldl (fun m e => m.insert e.key .pass) (Std.HashMap.emptyWithCapacity : Std.HashMap _ _)
  let baseline := eval nodes edges passResults
  if !baseline.releaseGreen then fs := fs.push (failure "baseline" ["release"])
  for n in baseline.nodes do
    if !n.isGreen then fs := fs.push (failure "baseline" [hashAnchor n.node])
  if (eval #[] #[] {}).releaseGreen || (eval nodes #[] {}).releaseGreen then fs := fs.push (failure "empty_green")
  let mut covered := #[]
  let mut ids := #[]
  for row in rows do
    let parsed := do
      let id ← str "policy/affected.toml" row "id"
      let fail ← str "policy/affected.toml" row "fail"
      let red ← strs "policy/affected.toml" row "expect_red"
      return (id, fail, red)
    let (id, fail, expected) ← match parsed with
      | .error f => return CoreOut.ofFindings #[f]
      | .ok x => pure x
    if ids.contains id then return CoreOut.ofFindings #[inputMalformed "policy/affected.toml" "duplicate case id"]
    ids := ids.push id
    let ca := identityAnchor id
    let some edge := edges.find? (·.key == fail)
      | fs := fs.push (failure "unknown" [ca]); continue
    covered := covered.push edge.key
    if expected.any (fun n => !nodes.contains n) || expected.toList.eraseDups.length != expected.size then
      fs := fs.push (failure "unknown" [ca])
    let own := closure (edges.map fun e => (e.fromNodes, e.toNode)) #[edge.toNode]
    if !sameSet own expected then fs := fs.push (failure "closure" [identityAnchor edge.id])
    for missing in #[false, true] do
      let result := if missing then .missing else .fail #[{ key := "plant", msg := "per-edge mutation" }]
      let report := eval nodes edges (passResults.insert edge.key result)
      let red := (report.nodes.filter (!·.isGreen)).map (·.node)
      for n in red do
        if !expected.contains n then fs := fs.push (failure (if missing then "cascade_missing" else "cascade") [ca, "extra", hashAnchor n])
        let ns := report.nodes.find? (·.node == n)
        if !(ns.bind (·.cause?)).any (fun s => containsSub s edge.check) then fs := fs.push (failure "cause" [ca, hashAnchor n])
      for n in expected do
        if !red.contains n then fs := fs.push (failure (if missing then "cascade_missing" else "cascade") [ca, "missing", hashAnchor n])
      let forward := computeCascade baseline report #[]
      let reverse := computeCascade report baseline #[]
      if !sameSet (forward.turnedRed.map (·.1)) expected || !sameSet reverse.turnedGreen expected then
        fs := fs.push (failure "report" [ca])
    let omitted := eval nodes edges (passResults.erase edge.key)
    if (omitted.nodes.find? (·.node == edge.toNode)).any (·.isGreen) then
      fs := fs.push (failure "missing_result_green" [hashAnchor edge.key])
  for sp in specs do
    let expanded := edges.filter (·.id == sp.id)
    let ends := if nodeTemplateHasUnit sp.toPat then #[expanded[0]!, expanded.back!] else #[expanded[0]!]
    for e in ends do
      if !covered.contains e.key then fs := fs.push (failure "uncovered" [identityAnchor sp.id])
  -- The complete per-edge corpus covers every source kind present in the shipped map: each kind (a node's first
  -- segment) is touched by a covered edge at some node of that kind. S5 review B-45 F2: per kind, not per node (a
  -- middle unit's `statement:I.2` is touched only by that unit's edges, for which the spec asks no case).
  let kindOf := fun (n : String) => (n.splitOn ":").headD n
  let mut kinds : Array String := #[]
  for n in nodes do
    if !kinds.contains (kindOf n) then kinds := kinds.push (kindOf n)
  for k in kinds do
    if !(edges.any (fun e => covered.contains e.key && (e.fromNodes.any (kindOf · == k) || kindOf e.toNode == k))) then
      fs := fs.push (failure "uncovered_kind" [identityAnchor k])
  return CoreOut.ofFindings fs

def core (inp : CoreIn) : IO CoreOut := checkWith inp

def control : Control := metadata "B-45" "engine_semantics" 1100 #["checker", "policy", "index"] "release:v1"
  #["baseline", "cascade", "cascade_missing", "cause", "report", "closure", "uncovered", "uncovered_kind", "unknown", "empty_green", "missing_result_green", "map_rejected"]
  (mkKey "cascade" [hashAnchor "prove_kernel@proof:I.1", "extra", hashAnchor "record:I.1"])
  #[("uncovered", "uncovered:overlaps_record"), ("missing", "input_missing:policy/affected.toml"),
    ("empty", "input_empty:policy/affected.toml"), ("malformed", "input_malformed:policy/affected.toml"),
    ("unreadable", "input_unreadable:policy/affected.toml"),
    ("reordered", mkKey "cascade" [hashAnchor "prove_kernel@proof:I.1", "extra", hashAnchor "record:I.1"])]
  #["units/units.json", "--policy:affected.toml", "checker/chain/LINKS.toml"] core
  "Independent affected sets are outside policy, never generated from the judged candidate. Installed map is located only through IO.appPath; a fixture run judges the map its fixture freezes, .v1-inputs/checker/chain/LINKS.toml."
end V1.Controls.B45

/-! ## Adapter -/
-- Tier file: registered solely through control.cores.
