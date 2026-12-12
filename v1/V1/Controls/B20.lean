import V1.Controls.B08
import V1.Controls.B09

namespace V1.Controls.B20
open V1 V1.Chain V1.Controls V1.Controls.B08

/-! ## Core -/

private def rol (x : UInt32) (n : UInt32) : UInt32 := (x <<< n) ||| (x >>> (32-n))

/-- FIPS 180 SHA-1, used only for Git's object identity. No git invocation. -/
def sha1 (raw : ByteArray) : String := Id.run do
  let mut bytes := raw.push 128
  while bytes.size % 64 != 56 do bytes := bytes.push 0
  let bits := raw.size.toUInt64 * 8
  for j in [:8] do bytes := bytes.push ((bits >>> ((7-j)*8).toUInt64).toUInt8)
  let mut h : Array UInt32 := #[0x67452301, 0xefcdab89, 0x98badcfe, 0x10325476, 0xc3d2e1f0]
  for block in [:bytes.size / 64] do
    let mut w : Array UInt32 := Array.replicate 80 0
    for j in [:16] do
      let mut v : UInt32 := 0
      for z in [:4] do v := (v <<< 8) ||| bytes[block*64+j*4+z]!.toUInt32
      w := w.set! j v
    for j in [16:80] do w := w.set! j (rol (w[j-3]! ^^^ w[j-8]! ^^^ w[j-14]! ^^^ w[j-16]!) 1)
    let mut a := h[0]!
    let mut b := h[1]!
    let mut c := h[2]!
    let mut d := h[3]!
    let mut e := h[4]!
    for j in [:80] do
      let (f, k) := if j < 20 then ((b &&& c) ||| ((~~~b) &&& d), (0x5a827999 : UInt32))
        else if j < 40 then (b ^^^ c ^^^ d, 0x6ed9eba1)
        else if j < 60 then ((b &&& c) ||| (b &&& d) ||| (c &&& d), 0x8f1bbcdc)
        else (b ^^^ c ^^^ d, 0xca62c1d6)
      let t := rol a 5 + f + e + k + w[j]!
      e := d; d := c; c := rol b 30; b := a; a := t
    let s := #[a,b,c,d,e]
    for j in [:5] do h := h.set! j (h[j]! + s[j]!)
  let digits := "0123456789abcdef".toList.toArray
  let mut out := ""
  for v in h do
    for j in [:8] do out := out.push digits[((v >>> ((7-j)*4).toUInt32) &&& 15).toNat]!
  return out

def commitId (body : String) : String :=
  sha1 ((s!"commit {body.toUTF8.size}".toUTF8.push 0) ++ body.toUTF8)

private def identity (a s : String) : Except Finding (String × String) := do
  let bad := inputMalformed a "invalid commit identity header"
  let [name, tail] := s.splitOn " <" | throw bad
  let [email, time] := tail.splitOn "> " | throw bad
  let [epoch, offset] := time.splitOn " " | throw bad
  if name.isEmpty || email.isEmpty || name.contains '<' || name.contains '>' ||
      email.any Char.isWhitespace || !email.contains '@' || email.contains '<' || email.contains '>' ||
      epoch.toNat?.isNone then throw bad
  let cs := offset.toList
  if cs.length != 5 || !(cs.head! == '+' || cs.head! == '-') || !(cs.drop 1).all Char.isDigit then throw bad
  let hh := (String.ofList (cs.drop 1 |>.take 2)).toNat!
  let mm := (String.ofList (cs.drop 3)).toNat!
  if hh > 23 || mm > 59 then throw bad
  return (name, email)

private def commitIdentities (body : String) : Except Finding ((String × String) × (String × String)) := do
  let a := "evidence/cutover/COMMIT.txt"
  let bad := inputMalformed a "invalid raw Git commit body"
  let sections := body.splitOn "\n\n"
  if sections.length < 2 || (trimStr (String.intercalate "\n\n" (sections.drop 1))).isEmpty then throw bad
  let headers := (sections.head!).splitOn "\n"
  if !(headers.headD "").startsWith "tree " || !hex40 (String.ofList ((headers.headD "").toList.drop 5)) then throw bad
  let mut author : Option (String × String) := none
  let mut committer : Option (String × String) := none
  for h in headers.drop 1 do
    if h.startsWith "parent " && author.isNone && committer.isNone then
      if !hex40 (String.ofList (h.toList.drop 7)) then throw bad
    else if h.startsWith "author " && author.isNone && committer.isNone then
      author := some (← identity a (String.ofList (h.toList.drop 7)))
    else if h.startsWith "committer " && author.isSome && committer.isNone then
      committer := some (← identity a (String.ofList (h.toList.drop 10)))
    else throw bad
  let some authorValue := author | throw bad
  let some committerValue := committer | throw bad
  return (authorValue, committerValue)

def core (inp : CoreIn) : IO CoreOut := do
  let result : ExceptT Finding IO CoreOut := do
    let ct ← ExceptT.mk (evidenceText inp "cutover/CUTOVER.toml")
    let ca := "evidence/cutover/CUTOVER.toml"
    let c ← liftE (toml ca ct)
    let commit ← liftE (req ca c "commit")
    let _ ← liftE (req ca c "at" >>= instant ca)
    if !hex40 commit then throw (inputMalformed ca "commit must be 40 lower-case hex digits")
    let body ← ExceptT.mk (evidenceText inp "cutover/COMMIT.txt")
    let (author, committer) ← liftE (commitIdentities body)
    let it ← ExceptT.mk (evidenceText inp "approvals/LINE-IDENTITY.toml")
    let ia := "evidence/approvals/LINE-IDENTITY.toml"
    let i ← liftE (toml ia it)
    let name ← liftE (req ia i "name")
    let email ← liftE (req ia i "email")
    let ruling ← liftE (req ia i "ruling")
    if !ruling.startsWith "R" || !((String.ofList (ruling.toList.drop 1)).toNat?).any (· >= 382) ||
        !email.contains '@' || email.any Char.isWhitespace then throw (inputMalformed ia "unresolved approved line identity")
    let mt ← ExceptT.mk (evidenceText inp "cutover/MAIN-AUTHORS.tsv")
    let ma := "evidence/cutover/MAIN-AUTHORS.tsv"
    let rows ← liftE (tsv ma mt #["commit", "author_name", "author_email"])
    if !unique (rows.map (·[0]!)) then throw (inputMalformed ma "duplicate public-main commit")
    let st ← ExceptT.mk (evidenceText inp "signoff/APPROVAL.toml")
    let sa := "evidence/signoff/APPROVAL.toml"
    let s ← liftE (toml sa st)
    let signoff ← liftE (digestField sa s "name_sha256")
    let mut fs := #[]
    if commitId body != commit then fs := fs.push (fail "evidence_unbound" "cutover" "Git commit object id differs from raw body")
    for r in rows do
      if !hex40 r[0]! then throw (inputMalformed ma "invalid main commit id")
      if r[1]! != name || r[2]! != email then fs := fs.push (fail "main_identity_differs" (hashAnchor r[0]!) "public-main identity differs")
    for (role, ident) in #[("author", author), ("committer", committer)] do
      if ident.1 != name then fs := fs.push (fail (role ++ "_name_mismatch") "cutover" "cutover name differs from approved line")
      if ident.2 != email then fs := fs.push (fail (role ++ "_email_mismatch") "cutover" "cutover address differs from approved line")
    -- B-09 pins the sign-off as the SHA-256 of the name in NFC (`B09.nfc`): hash the author name in the same form, so
    -- that a decomposed spelling of the owner name is still the owner (R382.5 keeps the two distinct).
    if Base.Sha256.digest (B09.nfc author.1).toUTF8 == signoff then fs := fs.push (fail "author_is_signoff" "cutover" "line author must differ from signoff owner")
    return CoreOut.ofFindings fs
  match ← result.run with
  | .ok out => return out
  | .error f => return CoreOut.ofFindings #[f]

def control : Control := {
  id := "B-20", family := "release", scope := "global", control := "Cutover author and committer are the approved line identity"
  redWhen := "unbound commit or wrong identity", upstream := "cutover and approval evidence", release := "v1"
  edges := #[{ id := "cutover_author", fromPats := #["evidence", "cutover"], toPat := "release:v1", check := "cutover_author", status := .built, order := 1020 }]
  routes := #[{ check := "cutover_author", clean := "testdata/chain/B-20/clean", plant := "testdata/chain/B-20/plant-author", target := "release:v1", key := "author_name_mismatch:cutover" }]
  plants := #[
    { check := "cutover_author", fixture := "testdata/chain/B-20/plant-committer", target := "release:v1", key := "committer_name_mismatch:cutover" },
    { check := "cutover_author", fixture := "testdata/chain/B-20/plant-digits", target := "release:v1", key := "main_identity_differs:h880474572519" },
    { check := "cutover_author", fixture := "testdata/chain/B-20/plant-empty", target := "release:v1", key := "input_empty:evidence/cutover/CUTOVER.toml" },
    { check := "cutover_author", fixture := "testdata/chain/B-20/plant-main", target := "release:v1", key := "main_identity_differs:hebfe4523a543" },
    { check := "cutover_author", fixture := "testdata/chain/B-20/plant-malformed", target := "release:v1", key := "input_malformed:evidence/cutover/CUTOVER.toml" },
    { check := "cutover_author", fixture := "testdata/chain/B-20/plant-missing-commit", target := "release:v1", key := "input_missing:evidence/cutover/COMMIT.txt" },
    { check := "cutover_author", fixture := "testdata/chain/B-20/plant-missing-cutover", target := "release:v1", key := "input_missing:evidence/cutover/CUTOVER.toml" },
    { check := "cutover_author", fixture := "testdata/chain/B-20/plant-missing-evidence", target := "release:v1", key := "input_missing:--evidence" },
    { check := "cutover_author", fixture := "testdata/chain/B-20/plant-missing-identity", target := "release:v1", key := "input_missing:evidence/approvals/LINE-IDENTITY.toml" },
    { check := "cutover_author", fixture := "testdata/chain/B-20/plant-missing-main", target := "release:v1", key := "input_missing:evidence/cutover/MAIN-AUTHORS.tsv" },
    { check := "cutover_author", fixture := "testdata/chain/B-20/plant-missing-signoff", target := "release:v1", key := "input_missing:evidence/signoff/APPROVAL.toml" },
    { check := "cutover_author", fixture := "testdata/chain/B-20/plant-reorder", target := "release:v1", key := "main_identity_differs:hebfe4523a543" },
    { check := "cutover_author", fixture := "testdata/chain/B-20/plant-signoff", target := "release:v1", key := "author_is_signoff:cutover" },
    { check := "cutover_author", fixture := "testdata/chain/B-20/plant-unbound", target := "release:v1", key := "evidence_unbound:cutover" },
    { check := "cutover_author", fixture := "testdata/chain/B-20/plant-unreadable", target := "release:v1", key := "input_unreadable:evidence/cutover/CUTOVER.toml" },
  ]
  inputs := #["--evidence:cutover/CUTOVER.toml", "--evidence:cutover/COMMIT.txt", "--evidence:cutover/MAIN-AUTHORS.tsv", "--evidence:approvals/LINE-IDENTITY.toml", "--evidence:signoff/APPROVAL.toml"]
  causes := #["evidence_unbound", "main_identity_differs", "author_name_mismatch", "author_email_mismatch", "committer_name_mismatch", "committer_email_mismatch", "author_is_signoff"]
  cores := #[("cutover_author", .global core)]
}
end V1.Controls.B20

/-! ## Adapter -/
-- File-tier adapter is generated from control.cores.
