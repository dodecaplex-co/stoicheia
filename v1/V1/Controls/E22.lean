import V1.Controls.Core
import V1.Controls.Adapt
import V1.Controls.Shared.TreeInputs

namespace V1.Controls.E22
open V1 V1.Chain V1.Controls

/-! ## Core -/

def logPath : String := "model/CHECK.log"
def lockPath : String := "model/lock.sha256"

/-- Exactly one complete field, accepting the log's whitespace, `=` or `:` separator
(V1/Controls/E22.lean:15). -/
def logField (text key : String) : Option String := Id.run do
  let mut values : Array String := #[]
  for raw in text.splitOn "\n" do
    let line := trimStr raw
    if !line.startsWith key then continue
    let val? := match line.toList.drop key.length with
      | [] => some "" | '=' :: cs | ':' :: cs => some (trimStr (String.ofList cs))
      | c :: cs => if !c.isWhitespace then none else match (trimStr (String.ofList cs)).toList with
        | '=' :: ds | ':' :: ds => some (trimStr (String.ofList ds)) | ds => some (String.ofList ds)
    if let some v := val? then
      if v.isEmpty || v.toList.any (fun c => c.isWhitespace || c == '=' || c == ':') then return none
      values := values.push v
  match values.toList with | [value] => some value | _ => none

/-- One lock pin, either a bare digest or sha256sum's Certificate/axioms.lock row;
comments and blank lines are ignored (V1/Controls/E22.lean:31). -/
def lockDigest (text : String) : Option String := do
  let lines := (text.splitOn "\n").map trimStr
    |>.filter (fun s => !s.isEmpty && !s.startsWith "#")
  let [line] := lines | none
  let words := ((line.replace "\t" " ").splitOn " ").filter (!·.isEmpty)
  let digest ← match words with
    | [digest] => some digest
    | [digest, path] =>
      if path == "Certificate/axioms.lock" || path == "*Certificate/axioms.lock" then some digest else none
    | _ => none
  if digest.length == 64 && digest.toList.all (fun c => c.isDigit || ('a' ≤ c && c ≤ 'f')) then
    some digest
  else none

def core (inp : CoreIn) : IO CoreOut := Shared.withTreeInputs inp do
  let mut fs : Array Finding := #[]
  let log ← readEvidence inp logPath
  let pin ← readEvidence inp lockPath
  let lock ← inp.readDeclared "Certificate/axioms.lock"
  let manifest ← inp.readDeclared "MANIFEST.tsv"
  for result in #[log, pin, lock, manifest] do
    if let .error f := result then fs := fs.push f
  if !fs.isEmpty then return .ofFindings fs
  let .ok log := log | return .ofFindings fs
  let .ok pin := pin | return .ofFindings fs
  let .ok lock := lock | return .ofFindings fs
  let .ok manifest := manifest | return .ofFindings fs
  if (trimStr lock).isEmpty then
    fs := fs.push (inputEmpty "Certificate/axioms.lock" "empty cut lock (V1/Controls/E22.lean:58)")
  if (trimStr manifest).isEmpty then
    fs := fs.push (inputEmpty "MANIFEST.tsv" "empty cut manifest (V1/Controls/E22.lean:60)")
  if !fs.isEmpty then return .ofFindings fs
  if lockDigest pin != some (sha256Hex lock.toUTF8) then
    fs := fs.push { key := "model_lock_mismatch", msg := "model lock pin differs from the cut's lock digest (V1/Controls/E22.lean:63)" }
  if logField log "edition_manifest" != some (sha256Hex manifest.toUTF8) then
    fs := fs.push { key := "model_edition_mismatch", msg := "model check names another or no edition digest (V1/Controls/E22.lean:65)" }
  if logField log "verdict" != some "GREEN" then
    fs := fs.push { key := "model_not_green", msg := "model check has no unique GREEN verdict (V1/Controls/E22.lean:67)" }
  return .ofFindings fs

def control : Control := {
  id := "E22", family := "edition", scope := "global"
  control := "Formal model check bound to the cut (V1/Controls/E22.lean:45)"
  redWhen := "model lock mismatch, edition mismatch, verdict not GREEN, or missing input (V1/Controls/E22.lean:45)"
  upstream := "E03", release := "v1"
  note := "Evidence model/CHECK.log and model/lock.sha256 checked against cut bytes (V1/Controls/E22.lean:45)"
  edges := #[{
    id := "model_check", fromPats := #["foundations", "index", "evidence", "checker"]
    toPat := "book:I", check := "model_check", status := .built, order := 1820
    note := "Model lock, edition digest and GREEN verdict bound to the cut (V1/Controls/E22.lean:45)"
  }]
  routes := #[{
    check := "model_check", clean := "testdata/chain/E22/clean", plant := "testdata/chain/E22/plant-lock"
    target := "book:I", key := "model_lock_mismatch"
  }]
  plants := #[
    { check := "model_check", fixture := "testdata/chain/E22/plant-edition", target := "book:I", key := "model_edition_mismatch" },
    { check := "model_check", fixture := "testdata/chain/E22/plant-verdict", target := "book:I", key := "model_not_green" },
    { check := "model_check", fixture := "testdata/chain/E22/plant-log-missing", target := "book:I", key := "input_missing:evidence/model/CHECK.log" },
    { check := "model_check", fixture := "testdata/chain/E22/plant-lock-missing", target := "book:I", key := "input_missing:evidence/model/lock.sha256" }
  ]
  inputs := #["Certificate/axioms.lock", "MANIFEST.tsv", "--evidence:model/CHECK.log", "--evidence:model/lock.sha256"]
  causes := #["model_lock_mismatch", "model_edition_mismatch", "model_not_green"]
  cores := #[("model_check", .global core)]
}
end V1.Controls.E22

/-! ## Adapter -/
