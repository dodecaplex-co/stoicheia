import V1.Common
import Base.IpAddress
import Base.Utf8

namespace V1

inductive ScanKind where
  | place | symlink | keyfile | binary | name | credential | home | email | host | ip | ruling | factory
  deriving Repr, BEq, DecidableEq, Hashable, Inhabited

def ScanKind.toString : ScanKind → String
  | .place => "place"
  | .symlink => "symlink"
  | .keyfile => "keyfile"
  | .binary => "binary"
  | .name => "name"
  | .credential => "credential"
  | .home => "home"
  | .email => "email"
  | .host => "host"
  | .ip => "ip"
  | .ruling => "ruling"
  | .factory => "factory"

def ScanKind.parse? : String → Option ScanKind
  | "place" => some .place
  | "symlink" => some .symlink
  | "keyfile" => some .keyfile
  | "binary" => some .binary
  | "name" => some .name
  | "credential" => some .credential
  | "home" => some .home
  | "email" => some .email
  | "host" => some .host
  | "ip" => some .ip
  | "ruling" => some .ruling
  | "factory" => some .factory
  | _ => none


structure PrivateWords where
  words : Array (String × Bool) := #[]
  deriving Inhabited

def parsePrivateWords (txt : String) : Except String PrivateWords := do
  let doc ← parseTomlStr txt
  let some fields := valDict? doc | throw "expected table"
  if fields.any (fun (k, _) => k != "schema" && k != "word") then throw "unknown private-words field"
  if valFieldStr? doc "schema" != some "stoicheia.private-words/1" then throw "bad private-words schema"
  let some rows := valField? doc "word" >>= valList? | throw "missing words"
  if rows.isEmpty then throw "empty words"
  let mut words := #[]
  for row in rows do
    let some fs := valDict? row | throw "invalid word"
    if fs.any (fun (k, _) => !#["text", "fold", "why"].contains k) then throw "unknown word field"
    let some text := valFieldStr? row "text" | throw "missing word text"
    let some why := valFieldStr? row "why" | throw "missing word reason"
    if (trimStr text).isEmpty || text.contains '\n' || text.contains '\r' || (trimStr why).isEmpty then throw "invalid word"
    let fold ← match valField? row "fold" with
      | none => pure false
      | some (.bool b) => pure b
      | _ => throw "invalid fold"
    if words.any (fun (s, f) => s == text && f == fold) then throw "duplicate word"
    words := words.push (text, fold)
  return { words }

private def wordChar (c : Char) : Bool := c.isAlphanum || c == '_'

def rulingIds (line : String) : Array String := Id.run do
  let cs := line.toList.toArray
  let mut out := #[]
  let mut i := 0
  while i < cs.size do
    if cs[i]! == 'R' && (i == 0 || !wordChar cs[i-1]!) then
      let mut j := i + 1
      while j < cs.size && cs[j]!.isDigit do j := j + 1
      let n := j - i - 1
      if (n == 3 || n == 4) && (j == cs.size || !wordChar cs[j]!) then
        if j + 1 < cs.size && cs[j]! == '.' && cs[j+1]!.isDigit then
          j := j + 1
          while j < cs.size && cs[j]!.isDigit do j := j + 1
        if j == cs.size || !wordChar cs[j]! then
          out := out.push (String.ofList (cs.extract i j).toList)
          i := j
          continue
    i := i + 1
  return out

def rulingIdAt? (line : String) : Option String := (rulingIds line)[0]?

def publicWordHits (line : String) (spec : PrivateWords) : Array (ScanKind × String) := Id.run do
  let mut hits := (rulingIds line).map fun s => (ScanKind.ruling, s)
  for (word, fold) in spec.words do
    let cs := (if fold then line.toLower else line).toList.toArray
    let needle := (if fold then word.toLower else word).toList.toArray
    if needle.isEmpty || needle.size > cs.size then continue
    for i in [:cs.size - needle.size + 1] do
      if cs.extract i (i + needle.size) == needle &&
          (i == 0 || !wordChar cs[i-1]!) &&
          (i + needle.size == cs.size || !wordChar cs[i+needle.size]!) then
        hits := hits.push (.factory, word)
  return hits
structure NamesSpec where
  givens : Array String := #[]
  families : Array String := #[]
  companies : Array String := #[]
  hosts : Array String := #[]
  literals : Array String := #[]
  literalPhrases : Array (Array String) := #[]
  literalRaws : Array String := #[]
  deriving Inhabited

structure AllowKey where
  file : String
  kind : ScanKind
  sha : String
  deriving BEq, Hashable, Repr, Inhabited

structure RawFinding where
  file : String
  line : Nat
  kind : ScanKind
  lineSha : String
  excusable : Bool
  deriving Repr, BEq, Inhabited

abbrev AllowList := List (AllowKey × Nat)

private def decAllow (allow : AllowList) (k : AllowKey) : Option AllowList :=
  match allow with
  | [] => none
  | (k', n) :: rest =>
    if k' == k then
      if n > 0 then some ((k', n - 1) :: rest) else none
    else
      (decAllow rest k).map fun r => (k', n) :: r

def applyAllow (allow : AllowList) (fs : List RawFinding) : List RawFinding × Nat :=
  match fs with
  | [] => ([], 0)
  | f :: rest =>
    if f.excusable then
      match decAllow allow ⟨f.file, f.kind, f.lineSha⟩ with
      | some allow' =>
        let (unex, exc) := applyAllow allow' rest
        (unex, exc + 1)
      | none =>
        let (unex, exc) := applyAllow allow rest
        (f :: unex, exc)
    else
      let (unex, exc) := applyAllow allow rest
      (f :: unex, exc)

theorem nonExcusable_survives_allow (f : RawFinding) (hf : f.excusable = false)
    (allow : AllowList) : (applyAllow allow [f]).1 = [f] := by
  simp [applyAllow, hf]

theorem empty_allow_excuses_none (fs : List RawFinding) :
    (applyAllow [] fs).2 = 0 := by
  induction fs with
  | nil => rfl
  | cons f rest ih =>
    cases hf : f.excusable <;> simp [applyAllow, decAllow, hf, ih]

private def tokenizeWordsLower (line : String) : Array (String × String) := Id.run do
  -- Returns (wordLower, trailingPunctAfterWord)
  let cs := line.toList.toArray
  let n := cs.size
  let mut out := #[]
  let mut i := 0
  while i < n do
    if cs[i]!.isAlphanum || cs[i]! == '_' then
      let start := i
      while i < n && (cs[i]!.isAlphanum || cs[i]! == '_') do i := i + 1
      let w := (String.ofList (cs.extract start i).toList).toLower
      let p := if i < n then String.singleton cs[i]! else ""
      out := out.push (w, p)
    else
      i := i + 1
  return out

def parseNamesFile (p : System.FilePath) : IO (Except String NamesSpec) := do
  match ← readUtf8File p with
  | .error e => return .error e
  | .ok text =>
    let mut spec : NamesSpec := {}
    let mut lineNo := 0
    for raw in (text.replace "\r\n" "\n").splitOn "\n" do
      lineNo := lineNo + 1
      let t := trimStr raw
      if t.isEmpty || t.startsWith "#" then continue
      let ws := t.splitOn " " |>.map trimStr |>.filter (!·.isEmpty)
      if ws.length < 2 then
        return .error s!"{p}:{lineNo}: expected '<kind> <value>'"
      let tag := ws.head!
      let val := String.intercalate " " ws.tail
      let low := val.toLower
      match tag with
      | "given" => spec := {spec with givens := spec.givens.push low}
      | "family" => spec := {spec with families := spec.families.push low}
      | "company" => spec := {spec with companies := spec.companies.push low}
      | "host" => spec := {spec with hosts := spec.hosts.push low}
      | "literal" =>
        let pWords := (tokenizeWordsLower low).map (·.1)
        if pWords.size == 1 && low == pWords[0]! then
          spec := {spec with literals := spec.literals.push pWords[0]!}
        else if !pWords.isEmpty then
          spec := {spec with literalPhrases := spec.literalPhrases.push pWords}
        else
          spec := {spec with literalRaws := spec.literalRaws.push low}
      | _ => return .error s!"{p}:{lineNo}: unknown directive '{tag}'"
    return .ok spec

private def isDigits (cs : List Char) : Bool := cs.all Char.isDigit

private def validCaptainStamp (s : String) : Bool :=
  -- Exact format: "captain YYYY-MM-DDTHH:MM:SS[+-]HHMM reviewed (<nonempty>)"
  if !s.startsWith "captain " then false
  else
    let rest := s.toList.drop 8
    if rest.length < 38 then false
    else
      let ts := rest.take 24
      let tail := String.ofList (rest.drop 24)
      match ts with
      | [y1,y2,y3,y4,'-',m1,m2,'-',d1,d2,'T',h1,h2,':',n1,n2,':',s1,s2,sg,z1,z2,z3,z4] =>
        isDigits [y1,y2,y3,y4,m1,m2,d1,d2,h1,h2,n1,n2,s1,s2,z1,z2,z3,z4] &&
        (sg == '+' || sg == '-') &&
        tail.startsWith " reviewed (" && tail.endsWith ")" && tail.length > 12
      | _ => false

def parseAllowFile (p : System.FilePath) : IO (Except String AllowList) := do
  match ← readUtf8File p with
  | .error e => return .error e
  | .ok text =>
    let lines := (text.replace "\r\n" "\n").splitOn "\n" |>.filter (fun l => !(trimStr l).isEmpty)
    if lines.isEmpty then return .error s!"{p}: missing ALLOW header"
    let header := lines.head!.splitOn "\t"
    if header != ["path", "file", "kind", "line_or_tree_sha", "reason", "reviewed"] then
      return .error s!"{p}: invalid ALLOW header"
    let mut counts : Std.HashMap AllowKey Nat := {}
    let mut rowNo := 1
    for raw in lines.tail do
      rowNo := rowNo + 1
      let cols := raw.splitOn "\t"
      if cols.length != 6 then
        return .error s!"{p}:{rowNo}: expected 6 tab-separated columns"
      let file := cols[1]!
      let kindStr := cols[2]!
      let sha := cols[3]!
      let reason := trimStr cols[4]!
      let stamp := cols[5]!
      if file.isEmpty || file.startsWith "./" || file.contains '*' || file.startsWith "/" then
        return .error s!"{p}:{rowNo}: invalid file path '{file}'"
      let some kind := ScanKind.parse? kindStr
        | return .error s!"{p}:{rowNo}: unknown kind '{kindStr}'"
      if !isHexLower64 sha then
        return .error s!"{p}:{rowNo}: line_or_tree_sha must be 64 lowercase hex digits"
      if reason.isEmpty then
        return .error s!"{p}:{rowNo}: empty reason"
      if !validCaptainStamp stamp then
        return .error s!"{p}:{rowNo}: missing or invalid captain stamp"
      let key : AllowKey := ⟨file, kind, sha⟩
      counts := counts.insert key ((counts[key]?).getD 0 + 1)
    return .ok counts.toList

private def credWords : List String :=
  ["key", "keys", "token", "tokens", "secret", "secrets", "credential", "credentials", "env"]

private def splitNameTokens (seg : String) : Array String := Id.run do
  let cs := seg.toList.toArray
  let mut out := #[]
  let mut cur : List Char := []
  let flush := fun (acc : Array String) (chars : List Char) =>
    if chars.isEmpty then acc else acc.push (String.ofList chars.reverse).toLower
  for i in [:cs.size] do
    let c := cs[i]!
    if !c.isAlphanum then
      out := flush out cur
      cur := []
    else
      if !cur.isEmpty then
        let prev := cur.head!
        let nextIsLower := i + 1 < cs.size && cs[i + 1]!.isLower
        if (prev.isLower && c.isUpper) || (prev.isUpper && c.isUpper && nextIsLower) ||
           (prev.isDigit != c.isDigit) then
          out := flush out cur
          cur := []
      cur := c :: cur
  return flush out cur

private def isCredFileName (name : String) : Bool :=
  let low := name.toLower
  low == ".env" || low.startsWith ".env." || low == ".envrc" ||
  low == ".netrc" || low == ".npmrc" || low == ".pypirc" ||
  low == ".gitconfig" || low == ".git-credentials" ||
  low == "authorized_keys" || low == "known_hosts" ||
  low == ".ssh" || low == ".codex" || low == ".aws" || low == "next-keys" ||
  low.startsWith "id_" ||
  endsWithAny low [".pem", ".key", ".pub", ".p12", ".pfx", ".p8", ".jks", ".keystore", ".kdbx"] ||
  (splitNameTokens name).any (fun t => credWords.contains t)

@[inline] private def isWordByte (b : UInt8) : Bool :=
  let c := b.toNat
  (48 ≤ c && c ≤ 57) || (65 ≤ c && c ≤ 90) || (97 ≤ c && c ≤ 122) || c == 95

@[inline] private def isAlnumB (b : UInt8) : Bool :=
  let c := b.toNat
  (48 ≤ c && c ≤ 57) || (65 ≤ c && c ≤ 90) || (97 ≤ c && c ≤ 122)

@[inline] private def isUpperB (b : UInt8) : Bool := 65 ≤ b.toNat && b.toNat ≤ 90
@[inline] private def isLowerB (b : UInt8) : Bool := 97 ≤ b.toNat && b.toNat ≤ 122
@[inline] private def isDigitB (b : UInt8) : Bool := 48 ≤ b.toNat && b.toNat ≤ 57
@[inline] private def isUpperDigitB (b : UInt8) : Bool := isUpperB b || isDigitB b
@[inline] private def isTokenCharB (b : UInt8) : Bool := isWordByte b || b == 45

private def bytesMatchAt (bs : ByteArray) (i : Nat) (pat : ByteArray) : Bool :=
  if i + pat.size > bs.size then false
  else Id.run do
    for j in [:pat.size] do
      if bs[i + j]! != pat[j]! then return false
    return true

private def countRun (bs : ByteArray) (i : Nat) (p : UInt8 → Bool) : Nat := Id.run do
  let mut j := i
  while j < bs.size && p bs[j]! do j := j + 1
  return j - i

private def countCredMatches (bs : ByteArray) : Nat := Id.run do
  let mut count := 0
  let mut i := 0
  let pKey := "PRIVATE KEY".toUTF8
  let pBegin := "BEGIN ".toUTF8
  let pPat := "github_pat_".toUTF8
  let pSk := "sk-".toUTF8
  let pAkia := "AKIA".toUTF8
  let pAsia := "ASIA".toUTF8
  let pAiza := "AIza".toUTF8
  let pYa29 := "ya29.".toUTF8
  let pEyj := "eyJ".toUTF8
  while i < bs.size do
    let c := bs[i]!
    let wb := i == 0 || !isWordByte bs[i - 1]!
    -- 1. BEGIN ([A-Z0-9]+ )*PRIVATE KEY
    if c == 66 && bytesMatchAt bs i pBegin then
      let mut j := i + 6
      let mut hit := false
      while j < bs.size do
        if bytesMatchAt bs j pKey then hit := true; j := j + pKey.size; break
        let w := countRun bs j isUpperDigitB
        if w > 0 && j + w < bs.size && bs[j + w]! == 32 then j := j + w + 1
        else break
      if hit then count := count + 1; i := j; continue
    -- 2. AKIA/ASIA + 16 [A-Z0-9]
    if (bytesMatchAt bs i pAkia || bytesMatchAt bs i pAsia) &&
        (i == 0 || !isUpperDigitB bs[i - 1]!) then
      let r := countRun bs (i + 4) isUpperDigitB
      if r == 16 then count := count + 1; i := i + 20; continue
    -- 3. gh[pousr]_[A-Za-z0-9]{30,}
    if wb && c == 103 && i + 4 < bs.size && bs[i + 1]! == 104 && bs[i + 3]! == 95 then
      let t := bs[i + 2]!
      if [112, 111, 117, 115, 114].contains t then
        let r := countRun bs (i + 4) isAlnumB
        if r ≥ 30 then count := count + 1; i := i + 4 + r; continue
    -- 4. github_pat_[A-Za-z0-9_]{30,}
    if wb && bytesMatchAt bs i pPat then
      let r := countRun bs (i + 11) isWordByte
      if r ≥ 30 then count := count + 1; i := i + 11 + r; continue
    -- 5. sk-[A-Za-z0-9_-]{20,}
    if wb && bytesMatchAt bs i pSk then
      let r := countRun bs (i + 3) isTokenCharB
      if r ≥ 20 then count := count + 1; i := i + 3 + r; continue
    -- 6. xox[abposr]-[A-Za-z0-9-]{10,}
    if wb && c == 120 && i + 5 < bs.size && bs[i + 1]! == 111 && bs[i + 2]! == 120 && bs[i + 4]! == 45 then
      let t := bs[i + 3]!
      if [97, 98, 112, 111, 115, 114].contains t then
        let r := countRun bs (i + 5) (fun b => isAlnumB b || b == 45)
        if r ≥ 10 then count := count + 1; i := i + 5 + r; continue
    -- 7. AIza[A-Za-z0-9_-]{35} or ya29.[A-Za-z0-9_-]{20,}
    if wb && bytesMatchAt bs i pAiza then
      let r := countRun bs (i + 4) isTokenCharB
      if r ≥ 35 then count := count + 1; i := i + 4 + r; continue
    if wb && bytesMatchAt bs i pYa29 then
      let r := countRun bs (i + 5) isTokenCharB
      if r ≥ 20 then count := count + 1; i := i + 5 + r; continue
    -- 8. JWT eyJ... .eyJ... .sig
    if wb && bytesMatchAt bs i pEyj then
      let r1 := countRun bs i isTokenCharB
      let d1 := i + r1
      if r1 ≥ 13 && d1 < bs.size && bs[d1]! == 46 && bytesMatchAt bs (d1 + 1) pEyj then
        let r2 := countRun bs (d1 + 1) isTokenCharB
        let d2 := d1 + 1 + r2
        if r2 ≥ 13 && d2 < bs.size && bs[d2]! == 46 then
          let r3 := countRun bs (d2 + 1) isTokenCharB
          if r3 ≥ 10 then count := count + 1; i := d2 + 1 + r3; continue
    -- 9. URL userinfo scheme://user:pass@host
    if bytesMatchAt bs i "://".toUTF8 && i > 0 then
      let mut s := i
      while s > 0 && (isAlnumB bs[s - 1]! || bs[s - 1]! == 43 || bs[s - 1]! == 45) do s := s - 1
      let scheme := (String.fromUTF8? (bs.extract s i)).getD "" |>.toLower
      if ["http", "https", "ftp", "ssh", "postgres", "postgresql", "mysql", "redis", "amqp", "mongodb"].contains scheme then
        let mut k := i + 3
        let mut colonAt : Option Nat := none
        let mut atAt : Option Nat := none
        while k < bs.size do
          let b := bs[k]!
          if b == 47 || b == 32 || b == 9 || b == 34 || b == 39 then break
          if b == 58 && colonAt.isNone then colonAt := some k
          else if b == 64 then atAt := some k; break
          k := k + 1
        if let (some cPos, some aPos) := (colonAt, atAt) then
          if cPos > i + 3 && aPos > cPos + 1 && aPos + 1 < bs.size && isAlnumB bs[aPos + 1]! then
            count := count + 1; i := aPos + 1; continue
    i := i + 1
  return count

private def isHomeSegChar (c : Char) : Bool :=
  c.isAlphanum || c == '.' || c == '_' || c == '-'

private def isRootPrefixBound (c : Char) : Bool :=
  !c.isAlphanum && c != '/' && c != '\\' && c != '.' && c != '_' && c != '-'

private def countHomeMatches (line : String) : Nat := Id.run do
  let cs := line.toList.toArray
  let n := cs.size
  let subEq := fun (idx : Nat) (s : String) =>
    let ps := s.toList.toArray
    idx + ps.size ≤ n && (Array.range ps.size).all (fun k => cs[idx + k]! == ps[k]!)
  let mut count := 0
  let mut i := 0
  while i < n do
    let c := cs[i]!
    if c == '/' then
      if subEq i "/Users/" && i + 7 < n && isHomeSegChar cs[i + 7]! then
        count := count + 1; i := i + 7; continue
      if subEq i "/home/" && i + 6 < n && isHomeSegChar cs[i + 6]! then
        count := count + 1; i := i + 6; continue
      if subEq i ("/" ++ "root/") && (i == 0 || isRootPrefixBound cs[i - 1]!) then
        count := count + 1; i := i + 6; continue
      if subEq i ("/" ++ "Downloads/") || subEq i ("/" ++ "tmp/claude-") || subEq i ("/" ++ "private/tmp/") ||
         subEq i ("/" ++ "private/var/") || subEq i ("/" ++ "var/folders/") then
        count := count + 1; i := i + 5; continue
    if c.isAlpha && i + 9 < n && (subEq (i + 1) ":\\Users\\" || subEq (i + 1) ":/Users/") &&
       isHomeSegChar cs[i + 9]! then
      count := count + 1; i := i + 9; continue
    if c == '~' && (i == 0 || isRootPrefixBound cs[i - 1]!) && i + 2 < n &&
       (cs[i + 1]!.isAlpha || cs[i + 1]! == '_') then
      let mut j := i + 2
      while j < n && isHomeSegChar cs[j]! do j := j + 1
      if j < n && cs[j]! == '/' then
        count := count + 1; i := j + 1; continue
    if (subEq i "sudo -u " || subEq i "ssh -l ") && (i == 0 || !cs[i - 1]!.isAlphanum) &&
       i + 8 < n && (cs[i + 8]!.isAlpha || cs[i + 8]! == '_') then
      count := count + 1; i := i + 8; continue
    if subEq i "user=" && (i == 0 || (!cs[i - 1]!.isAlphanum && cs[i - 1]! != '_')) &&
       i + 5 < n && (cs[i + 5]!.isAlpha || cs[i + 5]! == '_') then
      count := count + 1; i := i + 5; continue
    i := i + 1
  return count

private def isLocalEmailChar (c : Char) : Bool :=
  c.isAlphanum || c == '.' || c == '_' || c == '%' || c == '+' || c == '-'

private def isDomainChar (c : Char) : Bool :=
  c.isAlphanum || c == '.' || c == '-'

private def scanAtTokens (line : String) (spec : NamesSpec) : Nat × Nat := Id.run do
  let cs := line.toList.toArray
  let n := cs.size
  let mut emails := 0
  let mut hostAt := 0
  for i in [:n] do
    if cs[i]! != '@' || i == 0 || !isLocalEmailChar cs[i - 1]! then continue
    let mut l := i
    while l > 0 && isLocalEmailChar cs[l - 1]! do
      l := l - 1
    if l == i then continue
    let hasGhActionOwner := l ≥ 2 && cs[l - 1]! == '/' &&
      (cs[l - 2]!.isAlphanum || cs[l - 2]! == '-' || cs[l - 2]! == '_')
    let localPart := String.ofList (cs.extract l i).toList
    let mut r := i + 1
    while r < n && isDomainChar cs[r]! do r := r + 1
    while r > i + 1 && (cs[r - 1]! == '.' || cs[r - 1]! == '-') do r := r - 1
    if r <= i + 1 then continue
    let dom := String.ofList (cs.extract (i + 1) r).toList
    let domLow := dom.toLower
    if localPart.toLower == "line" && domLow == "next.invalid" then continue
    if localPart.toLower.startsWith "runner-" && domLow == "stoicheia-next" then continue
    let labels := dom.splitOn "."
    if labels.all (!·.isEmpty) && labels.length ≥ 2 &&
       labels.getLast!.length ≥ 2 && labels.getLast!.toList.all Char.isAlpha then
      emails := emails + 1
    else if !hasGhActionOwner && (Base.IpAddress.ipv4 (Base.str dom) || spec.hosts.contains domLow) then
      hostAt := hostAt + 1
  return (emails, hostAt)

private def stripTrailingDots (s : String) : String := Id.run do
  let mut cs := s.toList.reverse
  while !cs.isEmpty && cs.head! == '.' do cs := cs.tail
  return String.ofList cs.reverse

private def scanHostTokens (line : String) (spec : NamesSpec) : Nat := Id.run do
  let cs := line.toList.toArray
  let n := cs.size
  let suffixes := [".local", ".lan", ".internal", ".home.arpa", ".localdomain"]
  let mut count := 0
  let mut i := 0
  while i < n do
    let c := cs[i]!
    if c.isAlphanum || c == '-' then
      let start := i
      while i < n && (cs[i]!.isAlphanum || cs[i]! == '-' || cs[i]! == '.') do i := i + 1
      let tok := stripTrailingDots ((String.ofList (cs.extract start i).toList).toLower)
      let prevOk := start == 0 || (!cs[start - 1]!.isAlphanum && cs[start - 1]! != '_' && cs[start - 1]! != '.')
      let nextOk := i == n || (!cs[i]!.isAlphanum && cs[i]! != '_' && cs[i]! != '.')
      if prevOk && nextOk && !tok.isEmpty then
        if suffixes.any (fun s => tok.endsWith s && tok.length > s.length) then
          count := count + 1
        else if spec.hosts.contains tok then
          count := count + 1
    else
      i := i + 1
  return count

private def scanIpMatches (line : String) : Nat := Id.run do
  let cs := line.toList.toArray
  let n := cs.size
  let mut count := 0
  let mut i := 0
  while i < n do
    let c := cs[i]!
    if c.isDigit then
      let start := i
      while i < n && (cs[i]!.isDigit || cs[i]! == '.') do i := i + 1
      let prevOk := start == 0 || (!cs[start - 1]!.isAlphanum && cs[start - 1]! != '_' && cs[start - 1]! != '.')
      let nextOk := i == n || (!cs[i]!.isAlphanum && cs[i]! != '_' && cs[i]! != '.')
      if prevOk && nextOk then
        let tok := String.ofList (cs.extract start i).toList
        if tok.contains '.' && Base.IpAddress.ipv4 (Base.str tok) then
          count := count + 1
    else
      i := i + 1
  -- IPv6 scan (contiguous hex/colon/dot with at least 2 colons, not bare "::")
  let isV6Char := fun (ch : Char) =>
    ch.isDigit || ('a' ≤ ch && ch ≤ 'f') || ('A' ≤ ch && ch ≤ 'F') || ch == ':' || ch == '.'
  let mut j := 0
  while j < n do
    if isV6Char cs[j]! then
      let start := j
      let mut colons := 0
      while j < n && isV6Char cs[j]! do
        if cs[j]! == ':' then colons := colons + 1
        j := j + 1
      if colons ≥ 2 then
        let tok := String.ofList (cs.extract start j).toList
        if tok != "::" && Base.IpAddress.ipv6 (Base.str tok) then
          count := count + 1
    else
      j := j + 1
  return count

private def countNameMatches (words : Array (String × String)) (lineLow : String) (spec : NamesSpec) : Nat := Id.run do
  let mut count := 0
  for idx in [:words.size] do
    let (w, _) := words[idx]!
    let isSaId := w.startsWith "sa_" && w.length > 3 && (w.toList.drop 3).all Char.isDigit
    if spec.families.contains w || spec.literals.contains w || isSaId then
      count := count + 1
      continue
    -- Joined forms like given_family, given_company, givenfamily, givencompany
    let joined := spec.givens.any fun g =>
      (spec.families.any fun f => w == g ++ "_" ++ f || w == g ++ f) ||
      (spec.companies.any fun co => w == g ++ "_" ++ co || w == g ++ co)
    if joined then
      count := count + 1
      continue
    if idx + 1 < words.size then
      let w2 := words[idx + 1]!.1
      if spec.givens.contains w && spec.companies.contains w2 then
        count := count + 1
  for phrase in spec.literalPhrases do
    if phrase.isEmpty || words.size < phrase.size then continue
    for idx in [:words.size - phrase.size + 1] do
      let mut hit := true
      for k in [:phrase.size] do
        if words[idx + k]!.1 != phrase[k]! then
          hit := false
          break
      if hit then
        count := count + 1
  for rawLit in spec.literalRaws do
    if !rawLit.isEmpty then
      let occ := (lineLow.splitOn rawLit).length - 1
      count := count + occ
  return count

private def hasCrossLineName (prevWords curWords : Array (String × String)) (spec : NamesSpec) : Bool :=
  match prevWords.back?, curWords[0]? with
  | some (w1, _), some (w2, _) =>
    (spec.givens.contains w1 && (spec.families.contains w2 || spec.companies.contains w2)) ||
    (spec.families.contains w1 && spec.givens.contains w2) ||
    (spec.families.contains w2 && spec.givens.any fun g => w1.length == 1 && g.startsWith w1)
  | _, _ => false

private def decodeFileLines (bytes : ByteArray) : Except String (Array ByteArray) := do
  let utf8Bytes ←
    if bytes.size >= 4 &&
        ((bytes[0]! == 0 && bytes[1]! == 0 && bytes[2]! == 0xfe && bytes[3]! == 0xff) ||
         (bytes[0]! == 0xff && bytes[1]! == 0xfe && bytes[2]! == 0 && bytes[3]! == 0)) then
      match Base.Utf8.decodeJson bytes >>= Base.Utf8.encode with
      | .ok b => .ok b
      | .error _ => .error "binary"
    else if bytes.size >= 2 &&
        ((bytes[0]! == 0xfe && bytes[1]! == 0xff) || (bytes[0]! == 0xff && bytes[1]! == 0xfe)) then
      match Base.Utf8.decodeJson bytes >>= Base.Utf8.encode with
      | .ok b => .ok b
      | .error _ => .error "binary"
    else
      if bytes.data.any (· == 0) then .error "binary"
      else
        match Base.Utf8.decode bytes with
        | .ok _ => .ok bytes
        | .error _ => .error "binary"
  if utf8Bytes.data.any (· == 0) then .error "binary"
  let mut lines : Array ByteArray := #[]
  let mut start := 0
  for i in [:utf8Bytes.size] do
    if utf8Bytes[i]! == 10 then
      let stop := if i > start && utf8Bytes[i - 1]! == 13 then i - 1 else i
      lines := lines.push (utf8Bytes.extract start stop)
      start := i + 1
  if start < utf8Bytes.size then
    let stop := if utf8Bytes.size > start && utf8Bytes[utf8Bytes.size - 1]! == 13 then utf8Bytes.size - 1 else utf8Bytes.size
    lines := lines.push (utf8Bytes.extract start stop)
  return lines

partial def scanWalk (root : System.FilePath) (rel : String) (spec : NamesSpec)
    (filesScanned : Nat) (acc : Array RawFinding) (publicWords : PrivateWords := {}) : IO (Nat × Array RawFinding) := do
  let dir := if rel.isEmpty then root else root / rel
  let entries ← (dir.readDir)
  let sorted := entries.qsort (fun a b => a.fileName < b.fileName)
  let mut fCount := filesScanned
  let mut out := acc
  for entry in sorted do
    let name := entry.fileName
    let childRel := if rel.isEmpty then name else rel ++ "/" ++ name
    let md ← entry.path.symlinkMetadata
    match md.type with
    | .symlink =>
      out := out.push ⟨childRel, 0, .symlink, "", false⟩
    | .other =>
      out := out.push ⟨childRel, 0, .binary, "", false⟩
    | .dir =>
      if name == ".git" || name == ".lake" then
        out := out.push ⟨childRel, 0, .place, "", false⟩
      else
        if isCredFileName name then
          out := out.push ⟨childRel, 0, .keyfile, "", false⟩
        let (fc, nextOut) ← scanWalk root childRel spec fCount out publicWords
        fCount := fc
        out := nextOut
    | .file =>
      fCount := fCount + 1
      if isCredFileName name then
        -- T36: refuse credential-named file without opening its bytes
        out := out.push ⟨childRel, 0, .keyfile, "", false⟩
      else
        let bytes ← IO.FS.readBinFile entry.path
        match decodeFileLines bytes with
        | .error _ =>
          out := out.push ⟨childRel, 0, .binary, "", false⟩
        | .ok lineArr =>
          let mut prevWords : Array (String × String) := #[]
          for idx in [:lineArr.size] do
            let lineBytes := lineArr[idx]!
            let lineNo := idx + 1
            let lineStr := (String.fromUTF8? lineBytes).getD ""
            for (kind, _) in publicWordHits lineStr publicWords do
              out := out.push ⟨childRel, lineNo, kind, Base.Sha256.digest lineBytes, true⟩
            let cCred := countCredMatches lineBytes
            let cHome := countHomeMatches lineStr
            let (cEmail, cHostAt) := scanAtTokens lineStr spec
            let cHost := cHostAt + scanHostTokens lineStr spec
            let cIp := scanIpMatches lineStr
            let words := tokenizeWordsLower lineStr
            let cName := countNameMatches words lineStr.toLower spec
            let crossName := hasCrossLineName prevWords words spec
            if !words.isEmpty then prevWords := words
            if cCred > 0 || cHome > 0 || cEmail > 0 || cHost > 0 || cIp > 0 || cName > 0 then
              let sha := Base.Sha256.digest lineBytes
              for _ in [:cCred] do out := out.push ⟨childRel, lineNo, .credential, sha, true⟩
              for _ in [:cHome] do out := out.push ⟨childRel, lineNo, .home, sha, true⟩
              for _ in [:cEmail] do out := out.push ⟨childRel, lineNo, .email, sha, true⟩
              for _ in [:cHost] do out := out.push ⟨childRel, lineNo, .host, sha, true⟩
              for _ in [:cIp] do out := out.push ⟨childRel, lineNo, .ip, sha, true⟩
              for _ in [:cName] do out := out.push ⟨childRel, lineNo, .name, sha, true⟩
            if crossName then
              out := out.push ⟨childRel, lineNo, .name, "", false⟩
  return (fCount, out)

def scanDir (dir namesPath allowPath : System.FilePath) (publicWords : PrivateWords := {}) : IO (Outcome × String) := do
  if (← isSymlinkPath dir) || !(← isPathDir dir) then
    return (.badInput, s!"not a regular directory: {dir}")
  if (← isSymlinkPath namesPath) || !(← isRegularFile namesPath) then
    return (.badInput, s!"missing NAMES file: {namesPath}")
  if (← isSymlinkPath allowPath) || !(← isRegularFile allowPath) then
    return (.badInput, s!"missing ALLOW file: {allowPath}")

  let spec ← match ← parseNamesFile namesPath with
    | .ok s => pure s
    | .error e => return (.badInput, e)
  let allow ← match ← parseAllowFile allowPath with
    | .ok a => pure a
    | .error e => return (.badInput, e)

  let (filesScanned, rawFindings) ← scanWalk dir "" spec 0 #[] publicWords
  let (unexcused, excusedCount) := applyAllow allow rawFindings.toList
  for f in unexcused do
    eprintln s!"FIND {f.file}:{f.line} {f.kind.toString}"
  if unexcused.isEmpty then
    return (.pass, s!"files={filesScanned}, findings=0, excused={excusedCount}")
  else
    return (.fail, s!"files={filesScanned}, findings={unexcused.length}, excused={excusedCount}")

def runScan (args : List String) : IO UInt32 := do
  match args with
  | [dir, names, allow] =>
    if dir.startsWith "-" || names.startsWith "-" || allow.startsWith "-" then
      return ← printSummary "scan" .badInput "usage: v1 scan DIR NAMES ALLOW"
    let (o, detail) ← scanDir dir names allow
    printSummary "scan" o detail
  | [dir, names, allow, "--policy", policyDir] =>
    let policy : System.FilePath := policyDir
    if ← pathsOverlapOrSame (System.FilePath.mk dir) policy then
      return ← printSummary "scan" .badInput "policy overlaps scanned cut"
    let path := policy / "PRIVATE-WORDS.toml"
    if (← isSymlinkPath path) || !(← isRegularFile path) then
      return ← printSummary "scan" .badInput "missing PRIVATE-WORDS.toml"
    let words ← match ← readUtf8File path with
      | .error _ => return ← printSummary "scan" .badInput "unreadable PRIVATE-WORDS.toml"
      | .ok text => match parsePrivateWords text with
        | .error msg => return ← printSummary "scan" .badInput msg
        | .ok w => pure w
    let (o, detail) ← scanDir dir names allow words
    printSummary "scan" o detail
  | _ => printSummary "scan" .badInput "usage: v1 scan DIR NAMES ALLOW"

end V1
