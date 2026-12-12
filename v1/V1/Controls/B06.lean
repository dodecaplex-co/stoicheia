import V1.Controls.Core
import V1.Controls.Adapt

namespace V1.Controls.B06
open V1 V1.Chain V1.Controls

/-! ## Core -/

/-- R237.1: the owner names the Book I tag. No normalization is permitted. -/
def tagNameOk (s : String) : Bool := s == "stoicheia-book-I"

-- Batch-local shared input combinators. Other batch controls import this file; no frozen code copied.
abbrev CheckM := ExceptT CoreOut IO

def finding (key msg : String) : Finding := { key, msg }
def stop (f : Finding) : CheckM α := throw (CoreOut.ofFindings #[f])
def checked (x : Except Finding α) : CheckM α :=
  match x with | .ok a => pure a | .error f => stop f

def finish (x : CheckM (Array Finding)) : IO CoreOut := do
  match ← x.run with | .ok fs => return CoreOut.ofFindings fs | .error o => return o

/-- Preserve findings already obtained if a later bounded step cannot finish. -/
def retaining (fs : Array Finding) (action : CheckM α) : CheckM α := do
  let result : Except CoreOut α ← action.run
  match result with
  | .ok a => return a
  | .error out => throw (CoreOut.ofFindings fs ++ out)

def malformed (a : String) : CheckM α := stop (inputMalformed a "missing, invalid or duplicate field")
def require (a : String) (b : Bool) : CheckM Unit := if b then pure () else malformed a

def str (a : String) (d : Base.Value) (k : String) : CheckM String :=
  match valFieldStr? d k with | some s => pure s | none => malformed a

def strings (a : String) (d : Base.Value) (k : String) : CheckM (Array String) := do
  let some xs := valField? d k >>= valList? | malformed a
  let some ss := xs.mapM valStr? | malformed a
  return ss

def rows (a : String) (d : Base.Value) (k : String) : CheckM (Array Base.Value) := do
  let some xs := valField? d k >>= valList? | malformed a
  require a (xs.all (fun x => (valDict? x).isSome))
  return xs

def nat (a : String) (d : Base.Value) (k : String) : CheckM Nat :=
  match valField? d k with | some (.int n) => if n >= 0 then pure n.toNat else malformed a | _ => malformed a

def bool (a : String) (d : Base.Value) (k : String) : CheckM Bool :=
  match valField? d k with | some (.bool b) => pure b | _ => malformed a

def policyToml (inp : CoreIn) (rel : String) : CheckM Base.Value := do
  checked (parseTomlStrict ("policy/" ++ rel) (← checked (← readPolicy inp rel)))

def evidenceToml (inp : CoreIn) (rel : String) : CheckM Base.Value := do
  checked (parseTomlStrict ("evidence/" ++ rel) (← checked (← readEvidence inp rel)))

def hex40 (s : String) : Bool := s.length == 40 && s.toList.all V1.isHexLower

def unique (xs : Array String) : Bool := (xs.toList.eraseDups).length == xs.size

/-- The candidate's digest, `treeSha256`'s files and manifest (B-03 part 7, B-25 part 3; the `tree_sha256` that
    `v1 tag` and X10 bind): `defaultSkipDirs` at every level, the root `v1/` and `.DS_Store` left out (review W05 fix
    01). A symlink or special file is refused rather than skipped. Fixture mode also leaves out the root `.v1-inputs`
    packet, which holds the digest itself. Policy is external, so no PUBLIC-CUT exclusion is needed. -/
def pinDigest (tree : System.FilePath) (fixtureMode : Bool := false) : CheckM String := do
  let action : IO (Except Finding String) := do
   try
    let es ← walkTreeEntries tree defaultSkipDirs
      (checkerRootSkipDirs ++ if fixtureMode then [".v1-inputs"] else []) false
    if es.isEmpty then return .error (inputEmpty "tree/files" "empty source tree")
    let mut manifest := ""
    for (rel, kind) in es do
      if kind != .file then return .error (inputUnreadable "tree/files" s!"source symlink or special file: {rel}")
      if rel.toList.any Char.isWhitespace || rel.contains ':' then
        return .error (inputMalformed "tree/files" s!"source path cannot be represented in a manifest: {rel}")
      manifest := manifest ++ sha256Hex (← IO.FS.readBinFile (tree / rel)) ++ "  " ++ rel ++ "\n"
    return .ok (sha256Hex manifest.toUTF8)
   catch _ => return .error (inputUnreadable "tree/files" "cannot read source tree")
  checked (← action)

/-- Required tree text; regular, UTF-8 and nonempty, with stable path findings. -/
def treeText (inp : CoreIn) (rel : String) : CheckM String := do
  let action : IO (Except Finding String) := do
   try
    let mut cur := inp.tree
    let parts := (rel.splitOn "/").toArray
    for i in [:parts.size] do
      cur := cur / parts[i]!
      let m ← cur.symlinkMetadata
      if m.type == .symlink || (i + 1 == parts.size && m.type != .file) then
        return .error (inputUnreadable rel "nonregular tree input")
    match ← inp.readDeclared rel with
    | .error f => return .error f
    | .ok txt =>
      if txt.isEmpty then return .error (inputEmpty rel "empty tree input")
      return .ok txt
   catch e =>
    match e with
    | .noFileOrDirectory .. => return .error (inputMissing rel "tree input absent")
    | _ => return .error (inputUnreadable rel "tree input unreadable")
  checked (← action)

/-- The requested tag is the owner's word, X10's `evidence/release/OWNER-WORD.toml` (R664.11: the release's one
    owner-word file, in X10's form): its `given_at` is the word's date, and its optional `ref` is judged here (X10's
    parser allows the key and leaves it to this control). X10 binds the rest of the word (its digests, grant and time
    order) and B-04 binds it to the tag request. -/
def core (inp : CoreIn) : IO CoreOut := finish do
  let p ← policyToml inp "RELEASE.toml"
  let w ← evidenceToml inp "release/OWNER-WORD.toml"
  let name ← str "policy/RELEASE.toml" p "tag_name"
  let auth ← str "policy/RELEASE.toml" p "tag_authority"
  let tag ← str "evidence/release/OWNER-WORD.toml" w "tag"
  for k in #["tree_sha256", "ruling", "given_at", "owner", "words"] do
    let s ← str "evidence/release/OWNER-WORD.toml" w k
    require "evidence/release/OWNER-WORD.toml" (!(trimStr s).isEmpty)
  let mut fs := #[]
  if !tagNameOk name then fs := fs.push (finding ("policy_name:" ++ hashAnchor name) s!"policy tag is '{name}'")
  if !tagNameOk tag then fs := fs.push (finding ("request_name:" ++ hashAnchor tag) s!"requested tag is '{tag}'")
  if auth != "R237.1" then fs := fs.push (finding ("authority:" ++ hashAnchor auth) s!"tag authority is '{auth}'")
  if (valField? w "ref").isSome then
    let ref ← str "evidence/release/OWNER-WORD.toml" w "ref"
    if ref != "refs/tags/stoicheia-book-I" then
      fs := fs.push (finding ("ref:" ++ hashAnchor ref) s!"requested ref is '{ref}'")
  return fs




def control : Control := {
  id := "B-06", family := "release", scope := "global"
  control := "tag_name", redWhen := "release input violates the owner-ruled invariant"
  upstream := "registered input nodes", release := "v1"
  note := "Offline tier-file control; external policy and evidence; bounded process reads only"
  edges := #[{
    id := "tag_name", fromPats := #["release-inputs", "policy"], toPat := "release:v1"
    check := "tag_name", status := .built, order := 810 }]
  routes := #[{
    check := "tag_name", clean := "testdata/chain/B-06/clean"
    plant := "testdata/chain/B-06/plant-renamed", target := "release:v1", key := "policy_name:" ++ hashAnchor "stoicheia-v1" }]
  causes := #["policy_name", "request_name", "ref", "authority"]
  inputs := #["--policy:RELEASE.toml", "--evidence:release/OWNER-WORD.toml"]
  cores := #[("tag_name", .global core)]
  plants := #[
    { check := "tag_name", fixture := "testdata/chain/B-06/plant-lookalike", target := "release:v1", key := "request_name:" ++ hashAnchor "stoicheia-book-Ⅰ" },
    { check := "tag_name", fixture := "testdata/chain/B-06/plant-space", target := "release:v1", key := "request_name:" ++ hashAnchor "stoicheia-book-I " },
    { check := "tag_name", fixture := "testdata/chain/B-06/plant-ref", target := "release:v1", key := "ref:" ++ hashAnchor "refs/heads/stoicheia-book-I" },
    { check := "tag_name", fixture := "testdata/chain/B-06/plant-authority", target := "release:v1", key := "authority:" ++ hashAnchor "R000.0" },
    { check := "tag_name", fixture := "testdata/chain/B-06/plant-reordered", target := "release:v1", key := "request_name:" ++ hashAnchor "stoicheia-book-Ⅰ" },
    { check := "tag_name", fixture := "testdata/chain/B-06/plant-policy-missing", target := "release:v1", key := "input_missing:policy/RELEASE.toml" },
    { check := "tag_name", fixture := "testdata/chain/B-06/plant-evidence-missing", target := "release:v1", key := "input_missing:evidence/release/OWNER-WORD.toml" },
    { check := "tag_name", fixture := "testdata/chain/B-06/plant-policy-empty", target := "release:v1", key := "input_empty:policy/RELEASE.toml" },
    { check := "tag_name", fixture := "testdata/chain/B-06/plant-evidence-empty", target := "release:v1", key := "input_empty:evidence/release/OWNER-WORD.toml" },
    { check := "tag_name", fixture := "testdata/chain/B-06/plant-policy-malformed", target := "release:v1", key := "input_malformed:policy/RELEASE.toml" },
    { check := "tag_name", fixture := "testdata/chain/B-06/plant-evidence-malformed", target := "release:v1", key := "input_malformed:evidence/release/OWNER-WORD.toml" },
    { check := "tag_name", fixture := "testdata/chain/B-06/plant-policy-unreadable", target := "release:v1", key := "input_unreadable:policy/RELEASE.toml" },
    { check := "tag_name", fixture := "testdata/chain/B-06/plant-evidence-unreadable", target := "release:v1", key := "input_unreadable:evidence/release/OWNER-WORD.toml" },
    { check := "tag_name", fixture := "testdata/chain/B-06/plant-no-policy", target := "release:v1", key := "input_missing:--policy" },
    { check := "tag_name", fixture := "testdata/chain/B-06/plant-no-evidence", target := "release:v1", key := "input_missing:--evidence" },
  ]
}

end V1.Controls.B06

/-! ## Adapter -/
-- The frozen engine generates the adapter from control.cores.
