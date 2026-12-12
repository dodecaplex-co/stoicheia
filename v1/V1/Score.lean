import V1.Common
import Base.Sha256

namespace V1

def isNewItemId (s : String) : Bool :=
  s == "new" || (s.startsWith "new-" &&
    match s.toList.drop 4 with
    | c :: cs => '1' ≤ c && c ≤ '9' && cs.all (fun d => '0' ≤ d && d ≤ '9')
    | [] => false)

structure RubricItem where
  id : String
  part : Nat
  minStepQ : Nat
  capQ : Nat
  standing : Bool
  deriving Inhabited, Repr

/-- Exact 41-item Rubric v2 schedule (CRITERIA.toml [c6.rubric.2.items] & docs/RUBRIC.md),
    in quarter-points (1.0 = 4, 0.25 = 1, 15.0 = 60, 40.0 = 160, 95.0 = 380). -/
def rubricSchedule : Array RubricItem := #[
  ⟨"2.1",  2, 1, 4,  true⟩,  ⟨"2.2",  2, 2, 8,  false⟩, ⟨"2.3",  2, 4, 12, false⟩,
  ⟨"2.4",  2, 1, 4,  false⟩, ⟨"2.5",  2, 4, 12, false⟩, ⟨"2.6",  2, 4, 12, false⟩,
  ⟨"2.7",  2, 4, 12, false⟩,
  ⟨"3.1",  3, 3, 12, true⟩,  ⟨"3.2",  3, 1, 6,  true⟩,  ⟨"3.3",  3, 2, 6,  false⟩,
  ⟨"3.4",  3, 1, 2,  false⟩, ⟨"3.5",  3, 8, 8,  false⟩, ⟨"3.6",  3, 1, 1,  true⟩,
  ⟨"3.7",  3, 1, 1,  true⟩,  ⟨"3.8",  3, 2, 4,  true⟩,  ⟨"3.9",  3, 2, 4,  true⟩,
  ⟨"3.10", 3, 1, 2,  false⟩, ⟨"3.11", 3, 2, 8,  false⟩,
  ⟨"4.1",  4, 6, 18, false⟩, ⟨"4.2",  4, 2, 2,  true⟩,  ⟨"4.3",  4, 2, 2,  false⟩,
  ⟨"4.4",  4, 1, 2,  false⟩, ⟨"4.5",  4, 2, 6,  false⟩, ⟨"4.6",  4, 1, 4,  false⟩,
  ⟨"4.7",  4, 2, 4,  false⟩, ⟨"4.8",  4, 1, 2,  false⟩,
  ⟨"5.1",  5, 1, 8,  false⟩, ⟨"5.2",  5, 4, 12, false⟩, ⟨"5.3",  5, 2, 12, false⟩,
  ⟨"5.4",  5, 1, 6,  false⟩, ⟨"5.5",  5, 1, 6,  false⟩, ⟨"5.6",  5, 2, 8,  false⟩,
  ⟨"5.7",  5, 1, 2,  false⟩, ⟨"5.8",  5, 2, 2,  true⟩,  ⟨"5.9",  5, 1, 6,  false⟩,
  ⟨"5.10", 5, 1, 6,  false⟩, ⟨"5.11", 5, 1, 4,  false⟩, ⟨"5.12", 5, 1, 4,  false⟩,
  ⟨"5.13", 5, 2, 2,  false⟩, ⟨"5.14", 5, 2, 2,  true⟩,  ⟨"5.15", 5, 1, 4,  true⟩
]

def partScoreQ (costQ : Nat) : Nat :=
  60 - min 60 costQ

theorem partScoreQ_le_60 (costQ : Nat) : partScoreQ costQ ≤ 60 := by
  simp [partScoreQ]

theorem totalQ_le_400 (s a f v e : Nat)
    (hs : s ≤ 160) (ha : a ≤ 60) (hf : f ≤ 60) (hv : v ≤ 60) (he : e ≤ 60) :
    s + a + f + v + e ≤ 400 := by
  omega

/-- The whole-book pass bar in quarter-points: 94.0. Every reader's total must reach it. `scoreFiles` (`v1 score`,
    `v1 tag`) and X09's `book_score` read it here and nowhere else, and `policy/READERS.toml` must state it as
    `bar_q`. The unit reads' own bar (95: A-76's `policy/GATE-SCHEDULE.toml`, `Record`'s gate check) is not this. -/
def bookBarQ : Nat := 376

theorem allPassBar_implies_each_ge_bookBarQ (totals : List Nat)
    (h : totals.all (· ≥ bookBarQ) = true) : ∀ t ∈ totals, t ≥ bookBarQ := by
  intro t ht
  simpa using (List.all_eq_true.mp h) t ht

def fmtQ (q : Nat) : String :=
  let w := q / 4
  match q % 4 with
  | 0 => toString w
  | 1 => s!"{w}.25"
  | 2 => s!"{w}.5"
  | _ => s!"{w}.75"

/-- Strict JSON AST rejecting duplicate object keys, NaN/Infinity, and non-exact numbers. -/
private inductive SJson where
  | null
  | bool (b : Bool)
  | num (raw : String)
  | str (s : String)
  | arr (xs : Array SJson)
  | obj (ps : Array (String × SJson))
  deriving Inhabited

private def sjObj? : SJson → Option (Array (String × SJson))
  | .obj ps => some ps
  | _ => none

private def sjArr? : SJson → Option (Array SJson)
  | .arr xs => some xs
  | _ => none

private def sjStr? : SJson → Option String
  | .str s => some s
  | _ => none

private def sjNumRaw? : SJson → Option String
  | .num r => some r
  | _ => none

private def sjField? (v : SJson) (k : String) : Option SJson :=
  match v with
  | .obj ps => (ps.find? (·.1 == k)).map (·.2)
  | _ => none

private def sjFieldStr? (v : SJson) (k : String) : Option String :=
  sjField? v k >>= sjStr?

private def isJsonSpace (c : Char) : Bool :=
  c == ' ' || c == '\t' || c == '\n' || c == '\r'

private def skipJsonWs (a : Array Char) (i : Nat) : Nat := Id.run do
  let mut k := i
  while k < a.size && isJsonSpace a[k]! do k := k + 1
  return k

private def jsonHexVal (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - 48)
  else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 55)
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 87)
  else none

private def parseJsonHex4 (a : Array Char) (i : Nat) : Except String Nat := do
  if i + 4 > a.size then throw "JSON error: truncated \\u escape"
  let mut v := 0
  for j in [i : i + 4] do
    let some d := jsonHexVal a[j]! | throw "JSON error: invalid hex in \\u escape"
    v := v * 16 + d
  return v

private def parseSJsonString (a : Array Char) (start : Nat) : Except String (String × Nat) := do
  let mut i := start + 1
  let mut out : Array Char := #[]
  while i < a.size do
    let c := a[i]!
    i := i + 1
    if c == '"' then
      return (String.ofList out.toList, i)
    if c.toNat < 32 then
      throw "JSON error: unescaped control character in string"
    if c != '\\' then
      out := out.push c
    else
      if i >= a.size then throw "JSON error: unterminated escape"
      let e := a[i]!
      i := i + 1
      match e with
      | '"' => out := out.push '"'
      | '\\' => out := out.push '\\'
      | '/' => out := out.push '/'
      | 'b' => out := out.push '\x08'
      | 'f' => out := out.push '\x0c'
      | 'n' => out := out.push '\n'
      | 'r' => out := out.push '\r'
      | 't' => out := out.push '\t'
      | 'u' =>
        let v ← parseJsonHex4 a i
        i := i + 4
        if 0xd800 ≤ v && v ≤ 0xdbff then
          if i + 6 ≤ a.size && a[i]! == '\\' && a[i + 1]! == 'u' then
            let w ← parseJsonHex4 a (i + 2)
            if 0xdc00 ≤ w && w ≤ 0xdfff then
              let cp := 0x10000 + (v - 0xd800) * 1024 + (w - 0xdc00)
              out := out.push (Char.ofNat cp)
              i := i + 6
            else
              throw "JSON error: invalid low surrogate"
          else
            throw "JSON error: unpaired high surrogate"
        else if 0xdc00 ≤ v && v ≤ 0xdfff then
          throw "JSON error: unpaired low surrogate"
        else
          out := out.push (Char.ofNat v)
      | _ => throw s!"JSON error: invalid escape \\{e}"
  throw "JSON error: unterminated string"

private def parseSJsonNumber (a : Array Char) (start : Nat) : Except String (String × Nat) := do
  let mut i := start
  if i < a.size && a[i]! == '-' then i := i + 1
  if i >= a.size || !a[i]!.isDigit then throw "JSON error: invalid number"
  if a[i]! == '0' then
    i := i + 1
    if i < a.size && a[i]!.isDigit then throw "JSON error: leading zero in number"
  else
    while i < a.size && a[i]!.isDigit do i := i + 1
  if i < a.size && a[i]! == '.' then
    i := i + 1
    if i >= a.size || !a[i]!.isDigit then throw "JSON error: missing fraction digits"
    while i < a.size && a[i]!.isDigit do i := i + 1
  if i < a.size && (a[i]! == 'e' || a[i]! == 'E') then
    i := i + 1
    if i < a.size && (a[i]! == '+' || a[i]! == '-') then i := i + 1
    if i >= a.size || !a[i]!.isDigit then throw "JSON error: missing exponent digits"
    while i < a.size && a[i]!.isDigit do i := i + 1
  return (String.ofList (a.extract start i).toList, i)

private def startsWithChars (a : Array Char) (i : Nat) (s : String) : Bool :=
  let ps := s.toList.toArray
  i + ps.size ≤ a.size && (Array.range ps.size).all fun k => a[i + k]! == ps[k]!

private partial def parseSJsonVal (a : Array Char) (start : Nat) : Except String (SJson × Nat) := do
  let i := skipJsonWs a start
  if i >= a.size then throw "JSON error: unexpected end of input"
  let c := a[i]!
  if c == '"' then
    let (s, j) ← parseSJsonString a i
    return (.str s, j)
  if c == '{' then
    let mut ps : Array (String × SJson) := #[]
    let mut seen : Std.HashSet String := {}
    let mut j := skipJsonWs a (i + 1)
    if j < a.size && a[j]! == '}' then return (.obj ps, j + 1)
    while true do
      if j >= a.size || a[j]! != '"' then throw "JSON error: expected object key string"
      let (k, next) ← parseSJsonString a j
      if seen.contains k then
        throw s!"duplicate JSON key '{k}'"
      seen := seen.insert k
      j := skipJsonWs a next
      if j >= a.size || a[j]! != ':' then throw "JSON error: expected ':' after key"
      let (v, afterV) ← parseSJsonVal a (j + 1)
      ps := ps.push (k, v)
      j := skipJsonWs a afterV
      if j >= a.size then throw "JSON error: unterminated object"
      if a[j]! == '}' then return (.obj ps, j + 1)
      if a[j]! != ',' then throw "JSON error: expected ',' or '}' in object"
      j := skipJsonWs a (j + 1)
    throw "JSON error: unterminated object"
  if c == '[' then
    let mut xs : Array SJson := #[]
    let mut j := skipJsonWs a (i + 1)
    if j < a.size && a[j]! == ']' then return (.arr xs, j + 1)
    while true do
      let (v, afterV) ← parseSJsonVal a j
      xs := xs.push v
      j := skipJsonWs a afterV
      if j >= a.size then throw "JSON error: unterminated array"
      if a[j]! == ']' then return (.arr xs, j + 1)
      if a[j]! != ',' then throw "JSON error: expected ',' or ']' in array"
      j := skipJsonWs a (j + 1)
    throw "JSON error: unterminated array"
  if startsWithChars a i "null" then return (.null, i + 4)
  if startsWithChars a i "true" then return (.bool true, i + 4)
  if startsWithChars a i "false" then return (.bool false, i + 5)
  if c == '-' || c.isDigit then
    let (raw, j) ← parseSJsonNumber a i
    return (.num raw, j)
  throw s!"JSON error: unexpected token near '{c}'"

private def parseStrictJson (s : String) : Except String SJson := do
  let a := s.toList.toArray
  let (v, i) ← parseSJsonVal a 0
  if skipJsonWs a i != a.size then
    throw "JSON error: trailing characters"
  return v

private partial def sjCanonical : SJson → String
  | .null => "null"
  | .bool true => "true"
  | .bool false => "false"
  | .num raw => raw
  | .str s => Base.text (Base.Json.quote (Base.str s) false)
  | .arr xs => "[" ++ String.intercalate "," (xs.toList.map sjCanonical) ++ "]"
  | .obj ps =>
    let sorted := ps.qsort (fun a b => a.1 < b.1)
    "{" ++ String.intercalate "," (sorted.toList.map fun (k, v) =>
      Base.text (Base.Json.quote (Base.str k) false) ++ ":" ++ sjCanonical v) ++ "}"

def parseStrictDocument (text : String) : Except String Base.Value := do
  let d ← parseStrictJson text
  parseJsonStr (sjCanonical d)

/-- Parse exact finite decimal JSON number into exact quarter points (zero float rounding). -/
private def parseExactQuarterPts? (raw : String) (bounded : Bool := true) : Option Nat := Id.run do
  if raw.isEmpty || raw.startsWith "-" then return none
  let expParts := match raw.splitOn "e" with
    | [_] => raw.splitOn "E"
    | xs => xs
  let some (mantissa, expVal) := (match expParts with
    | [m] => some (m, (0 : Int))
    | [m, eStr] =>
      let negE := eStr.startsWith "-"
      let digitsStr := if eStr.startsWith "-" || eStr.startsWith "+" then
          String.ofList (eStr.toList.drop 1)
        else eStr
      digitsStr.toNat?.map fun ev => (m, if negE then -Int.ofNat ev else Int.ofNat ev)
    | _ => none) | return none
  let some (intPart, fracPart) := (match mantissa.splitOn "." with
    | [ip] => some (ip, "")
    | [ip, fp] => some (ip, fp)
    | _ => none) | return none
  if intPart.isEmpty then return none
  let allDigits := intPart ++ fracPart
  if !allDigits.toList.all Char.isDigit then return none
  let mut val : Nat := 0
  for c in allDigits.toList do
    val := val * 10 + (c.toNat - 48)
  if val == 0 then return some 0
  let totalExp : Int := expVal - Int.ofNat fracPart.length
  if totalExp ≥ 0 then
    let eNat := totalExp.toNat
    if bounded && eNat > 12 then return none
    let q := 4 * val * (10 ^ eNat)
    if !bounded || q ≤ 4000 then return some q else return none
  else
    let mut k := (-totalExp).toNat
    while k > 0 && val % 10 == 0 do
      val := val / 10
      k := k - 1
    if k > 2 then return none
    let denom := 10 ^ k
    if (4 * val) % denom != 0 then return none
    let q := (4 * val) / denom
    if !bounded || q ≤ 4000 then return some q else return none

private def valToQuarterPts? : SJson → Option Nat
  | .num raw => parseExactQuarterPts? raw
  | _ => none

private def extractLastJsonBlock (text : String) : Except String String := do
  let lines := (text.replace "\r\n" "\n").splitOn "\n"
  let mut inBlock := false
  let mut cur : Array String := #[]
  let mut blocks : Array String := #[]
  for line in lines do
    let t := trimStr line
    if !inBlock then
      if t == "```json" || t == "``` json" then
        inBlock := true
        cur := #[]
    else
      if t.startsWith "```" then
        blocks := blocks.push (String.intercalate "\n" cur.toList)
        inBlock := false
        cur := #[]
      else
        cur := cur.push line
  if inBlock then throw "unterminated ```json block"
  match blocks.back? with
  | none => throw "no fenced ```json block found"
  | some b => return b

structure OpenGap where
  reader : String
  item : String
  where_ : String
  severity : String
  what : String
  standing : Bool
  part : Nat := 0
  state : String := "open"
  book : String := "I"
  close : String := ""
  deriving Inhabited, Repr

structure ReaderReport where
  file : String
  canonPath : String := ""
  rawSha : String := ""
  jsonSha : String := ""
  identity? : Option String := none
  treeSha : Option String
  totalQ : Option Nat
  gaps : Array OpenGap
  errors : Array String
  role? : Option String := none
  family? : Option String := none
  model? : Option String := none
  scope? : Option String := none
  document : Base.Value := .null
  deriving Inhabited

def parseReaderText (text fileStr : String) (canonPath : String := "") (rawSha : String := "") : Except String ReaderReport := do
  let jsonStr ← match extractLastJsonBlock text with
    | .ok s => pure s
    | .error e => return {file := fileStr, canonPath, rawSha, treeSha := none, totalQ := none, gaps := #[], errors := #[s!"{fileStr}: {e}"]}
  let doc ← match parseStrictJson jsonStr with
    | .ok v => pure v
    | .error e => return {file := fileStr, canonPath, rawSha, treeSha := none, totalQ := none, gaps := #[], errors := #[s!"{fileStr}: {e}"]}
  if (sjObj? doc).isNone then
    return {file := fileStr, canonPath, rawSha, treeSha := none, totalQ := none, gaps := #[], errors := #[s!"{fileStr}: JSON root is not an object"]}

  let jsonSha := Base.Sha256.digest (sjCanonical doc).toUTF8
  let identity? := match sjFieldStr? doc "family" with
    | some f =>
      let t := trimStr f.toLower
      if t.isEmpty then none else some s!"family:{t}"
    | none =>
      match sjFieldStr? doc "reader" with
      | some r =>
        let t := trimStr r.toLower
        if t.isEmpty then none else some s!"reader:{t}"
      | none => none

  let mut errs : Array String := #[]
  let treeSha := sjFieldStr? doc "tree_sha256"
  match treeSha with
  | none => errs := errs.push s!"{fileStr}: missing tree_sha256"
  | some s => if !isHexLower64 s then errs := errs.push s!"{fileStr}: invalid tree_sha256 {s}"

  let mut s? : Option Nat := none
  let mut a? : Option Nat := none
  let mut f? : Option Nat := none
  let mut v? : Option Nat := none
  let mut e? : Option Nat := none
  let mut t? : Option Nat := none
  match sjField? doc "I" with
  | none =>
    errs := errs.push s!"{fileStr}: missing required 'I' summary object"
  | some scoreObj =>
    if (sjObj? scoreObj).isNone then
      errs := errs.push s!"{fileStr}: 'I' must be a JSON object"
    else
      let readPart := fun (k : String) (maxQ : Nat) =>
        match sjField? scoreObj k >>= valToQuarterPts? with
        | some q =>
          if q ≤ maxQ then (some q, none)
          else (some q, some s!"{fileStr}: {k}={fmtQ q} exceeds max {fmtQ maxQ}")
        | none => (none, some s!"{fileStr}: missing or invalid I.{k}")
      let (sv, eS) := readPart "statements" 160
      let (av, eA) := readPart "argument" 60
      let (fv, eF) := readPart "foundations" 60
      let (vv, eV) := readPart "verification" 60
      let (ev, eE) := readPart "edition" 60
      let (tv, eT) := readPart "total" 400
      s? := sv; a? := av; f? := fv; v? := vv; e? := ev; t? := tv
      for msg? in #[eS, eA, eF, eV, eE, eT] do
        if let some m := msg? then errs := errs.push m
      if let (some s, some a, some f, some v, some e, some t) := (s?, a?, f?, v?, e?, t?) then
        if s + a + f + v + e != t then
          errs := errs.push s!"{fileStr}: parts sum ({fmtQ (s + a + f + v + e)}) != total ({fmtQ t})"

  -- Validate items: all 41 schedule items must appear exactly once and in range
  let mut counts : Std.HashMap String Nat := {}
  let mut partCosts : Array Nat := #[0, 0, 0, 0, 0, 0]
  let mut newListIds : Std.HashSet String := {}
  let mut newParts : Std.HashMap String Nat := {}
  match sjField? doc "items" with
  | none => errs := errs.push s!"{fileStr}: missing items"
  | some itemsVal =>
    let mut entries : Array (String × SJson × Option Nat) := #[]
    if let some arr := sjArr? itemsVal then
      for inst in arr do
        if (sjObj? inst).isNone then
          errs := errs.push s!"{fileStr}: item entry must be an object"
          continue
        match sjFieldStr? inst "item", sjField? inst "points" with
        | some it, some ptsVal =>
          let partOpt := match sjField? inst "part" with
            | some (.num pr) =>
              match pr.toNat? with
              | some p => if 2 ≤ p && p ≤ 5 then some p else none
              | none => none
            | _ => none
          if isNewItemId it then
            for fld in #["reason", "evidence", "what"] do
              if (sjFieldStr? inst fld).all (fun v => (trimStr v).isEmpty) then
                errs := errs.push s!"{fileStr}: new item missing {fld}"
          if let some row := rubricSchedule.find? (·.id == it) then
            if (sjField? inst "part").isSome && partOpt != some row.part then
              errs := errs.push s!"{fileStr}: item {it} wrong part"
          entries := entries.push (it, ptsVal, partOpt)
        | _, _ => errs := errs.push s!"{fileStr}: malformed item entry"
    else if let some obj := sjObj? itemsVal then
      for (it, ptsVal) in obj do
        entries := entries.push (it, ptsVal, none)
    else
      errs := errs.push s!"{fileStr}: items must be a list or object"

    for (it, ptsVal, partOpt) in entries do
      if isNewItemId it && it != "new" then
        if newListIds.contains it then
          errs := errs.push s!"{fileStr}: duplicate item {it}"
        newListIds := newListIds.insert it
        if !newParts.contains it then newParts := newParts.insert it (partOpt.getD 0)
      match valToQuarterPts? ptsVal with
      | none => errs := errs.push s!"{fileStr}: invalid points for item {it}"
      | some ptsQ =>
        if isNewItemId it then
          match partOpt with
          | some p =>
            if ptsQ == 0 then errs := errs.push s!"{fileStr}: new item must have positive points"
            else partCosts := partCosts.set! p (partCosts[p]! + ptsQ)
          | none => errs := errs.push s!"{fileStr}: new item missing part 2..5"
        else
          match rubricSchedule.find? (·.id == it) with
          | none => errs := errs.push s!"{fileStr}: unknown item {it}"
          | some row =>
            let c := (counts[it]?).getD 0 + 1
            counts := counts.insert it c
            if c > 1 then
              errs := errs.push s!"{fileStr}: duplicate item {it}"
            if ptsQ > row.capQ then
              errs := errs.push s!"{fileStr}: item {it} value {fmtQ ptsQ} out of range (max {fmtQ row.capQ})"
            else if ptsQ > 0 && ptsQ % row.minStepQ != 0 then
              errs := errs.push s!"{fileStr}: item {it} value {fmtQ ptsQ} invalid step (min {fmtQ row.minStepQ})"
            partCosts := partCosts.set! row.part (partCosts[row.part]! + ptsQ)

    let mut missing : Array String := #[]
    for row in rubricSchedule do
      if (counts[row.id]?).getD 0 == 0 then missing := missing.push row.id
    if !missing.isEmpty then
      errs := errs.push s!"{fileStr}: missing item(s): {String.intercalate ", " missing.toList}"

    let partVals := #[(2, a?), (3, f?), (4, v?), (5, e?)]
    for (p, actual?) in partVals do
      if let some actual := actual? then
        let expected := partScoreQ partCosts[p]!
        if actual != expected then
          errs := errs.push s!"{fileStr}: part {p} score {fmtQ actual} != expected {fmtQ expected}"

  -- Proposals have a separate ledger: validate them and bind their gap ids, without
  -- charging their points in any of the approved schedule's main part scores.
  if let some proposals := sjField? doc "proposed_items" then
    match sjArr? proposals with
    | none => errs := errs.push s!"{fileStr}: proposed_items[0] must be a list"
    | some proposals =>
      let mut proposalIds : Std.HashSet String := {}
      for i in [:proposals.size] do
        let proposal := proposals[i]!
        let context := s!"{fileStr}: proposed_items[{i + 1}]"
        if (sjObj? proposal).isNone then
          errs := errs.push s!"{context} must be an object"
          continue
        let id := (sjFieldStr? proposal "id").getD ""
        let validId := isNewItemId id && id != "new"
        if !validId then errs := errs.push s!"{context} id must be new-N (N >= 1, no leading zero)"
        else
          if proposalIds.contains id || newListIds.contains id then
            errs := errs.push s!"{context} duplicate id {id}"
          proposalIds := proposalIds.insert id
        let part? := match sjField? proposal "part" with
          | some (.num n) => n.toNat?.filter (fun p => 2 ≤ p && p ≤ 5)
          | _ => none
        if part?.isNone then errs := errs.push s!"{context} part must be 2..5"
        if validId then
          if !newParts.contains id then newParts := newParts.insert id (part?.getD 0)
        let proposalQuarter := fun v => match v with
          | .num raw => parseExactQuarterPts? raw false
          | _ => none
        let points? := sjField? proposal "points" >>= proposalQuarter
        let cap? := sjField? proposal "cap" >>= proposalQuarter
        if points?.isNone || points? == some 0 then
          errs := errs.push s!"{context} points must be positive quarter points"
        if cap?.isNone then errs := errs.push s!"{context} cap must be nonnegative quarter points"
        if let (some points, some cap) := (points?, cap?) then
          if points > cap then errs := errs.push s!"{context} points exceed cap"
        for field in #["evidence", "close", "why_no_item"] do
          if (sjFieldStr? proposal field).all (fun s => (trimStr s).isEmpty) then
            errs := errs.push s!"{context} missing or empty {field}"

  let mut gaps : Array OpenGap := #[]
  match sjField? doc "gaps" with
  | none => errs := errs.push s!"{fileStr}: missing gaps array"
  | some gv =>
    match sjArr? gv with
    | none => errs := errs.push s!"{fileStr}: gaps must be an array"
    | some arr =>
      let mut gIdx := 0
      for g in arr do
        gIdx := gIdx + 1
        if (sjObj? g).isNone then
          errs := errs.push s!"{fileStr}: gap[{gIdx}] must be an object"
          continue
        let state ← match sjField? g "state" with
          | none => pure "open"
          | some (.str sv) =>
            if sv == "open" || sv == "closed" then pure sv
            else do errs := errs.push s!"{fileStr}: gap[{gIdx}] invalid state '{sv}'"; pure sv
          | some _ => do errs := errs.push s!"{fileStr}: gap[{gIdx}] state must be a string"; pure "open"

        let reqStr := fun (fld : String) =>
          match sjFieldStr? g fld with
          | some s =>
            let t := trimStr s
            if t.isEmpty then (none, some s!"{fileStr}: gap[{gIdx}] empty '{fld}'") else (some t, none)
          | none => (none, some s!"{fileStr}: gap[{gIdx}] missing string '{fld}'")

        let (sev?, eSev) := reqStr "severity"
        let (it?, eIt) := reqStr "item"
        let (bk?, eBk) := reqStr "book"
        let (wh?, eWh) := reqStr "where"
        let (wt?, eWt) := reqStr "what"
        let (cl?, eCl) := reqStr "close"
        for m? in #[eSev, eIt, eBk, eWh, eWt, eCl] do
          if let some m := m? then errs := errs.push m

        if let some sev := sev? then
          if !["blocking", "material", "minor"].contains sev then
            errs := errs.push s!"{fileStr}: gap[{gIdx}] invalid severity '{sev}'"
        if let some it := it? then
          let declaredNew := isNewItemId it && (it == "new" || newParts.contains it)
          if it != "1" && !declaredNew && (rubricSchedule.find? (·.id == it)).isNone then
            errs := errs.push s!"{fileStr}: gap[{gIdx}] unknown item '{it}'"
        if let some bk := bk? then
          if !["I", "II", "III", "all"].contains bk then
            errs := errs.push s!"{fileStr}: gap[{gIdx}] invalid book '{bk}'"

        if let (some sev, some it, some wh, some wt) := (sev?, it?, wh?, wt?) then
          let standing := (rubricSchedule.find? (·.id == it)).map (·.standing) |>.getD false
          let part := if it == "1" then 1 else if isNewItemId it then newParts.getD it 0
            else (rubricSchedule.find? (·.id == it)).map (·.part) |>.getD 0
          gaps := gaps.push {reader := fileStr, item := it, where_ := wh, severity := sev, what := wt, standing, part, state, book := bk?.getD "I", close := cl?.getD ""}

  return {file := fileStr, canonPath, rawSha, jsonSha, identity?, treeSha, totalQ := t?, gaps, errors := errs, role? := sjFieldStr? doc "role", family? := sjFieldStr? doc "family", model? := sjFieldStr? doc "model", scope? := sjFieldStr? doc "scope", document := (parseJsonStr (sjCanonical doc)).toOption.getD .null}

def parseReaderFile (path : System.FilePath) : IO (Except String ReaderReport) := do
  let fileStr := path.fileName.getD path.toString
  let canonPath ← try pure (← IO.FS.realPath path).toString catch _ => pure path.toString
  let rawBytes ← try IO.FS.readBinFile path catch _ => return .error s!"cannot read {fileStr}"
  let some text := String.fromUTF8? rawBytes | return .error s!"invalid UTF-8: {fileStr}"
  return parseReaderText text fileStr canonPath (Base.Sha256.digest rawBytes)

private def stripDelims (s : String) : String := Id.run do
  let leadChars := "([{\"<'` \t\n\r"
  let trailChars := ")]}\"'>` \t\n\r,;"
  let mut cs := s.toList
  while !cs.isEmpty && leadChars.contains cs.head! do cs := cs.tail
  cs := cs.reverse
  while !cs.isEmpty && trailChars.contains cs.head! do cs := cs.tail
  return String.ofList cs.reverse

private def normalizeRelPath (raw : String) : String := Id.run do
  let s0 := (stripDelims raw).replace "\\" "/"
  let s1 := (s0.splitOn "#").head!
  let s2 := (s1.splitOn ":").head!
  let mut s3 := stripDelims s2
  if s3.endsWith "." && s3 != "." && s3 != ".." && !s3.endsWith "/." && !s3.endsWith "/.." then
    s3 := String.ofList s3.toList.dropLast
  let mut parts : Array String := #[]
  for seg in s3.splitOn "/" do
    if seg.isEmpty || seg == "." then continue
    if seg == ".." then
      if !parts.isEmpty && parts.back! != ".." then parts := parts.pop
      else parts := parts.push ".."
    else
      parts := parts.push seg
  return (String.intercalate "/" parts.toList).toLower

private def placeTokens (s : String) : Array String := Id.run do
  let mut normStr := ""
  for c in s.toList do
    if c == ';' || c == ',' || c == '\t' || c == '\n' || c == '\r' then
      normStr := normStr.push ' '
    else
      normStr := normStr.push c
  let mut out : Array String := #[]
  for tok in normStr.splitOn " " do
    let np := normalizeRelPath tok
    if !np.isEmpty && np != "." && np != ".." && (np.contains '.' || np.contains '/') && !out.contains np then
      out := out.push np
  return out

def placeIdentity (s : String) : String :=
  let ts := placeTokens s
  if ts.isEmpty then (stripDelims s).toLower else String.intercalate " " ((ts.qsort (· < ·)).toList)

def samePlace (a b : String) : Bool :=
  let ta := placeTokens a
  let tb := placeTokens b
  if !ta.isEmpty && !tb.isEmpty then
    ta.any fun x => tb.contains x
  else
    (stripDelims a).toLower == (stripDelims b).toLower

def scoreFiles (files : Array System.FilePath) (expectedSha? : Option String := none) :
    IO (Outcome × String) := do
  if files.isEmpty then
    return (.badInput, "no reader files given")
  for f in files do
    if !(← isRegularFile f) then
      return (.badInput, s!"missing reader file: {f}")

  let mut reports : Array ReaderReport := #[]
  for f in files do
    match ← parseReaderFile f with
    | .error ioErr => return (.badInput, ioErr)
    | .ok r => reports := reports.push r

  let mut allErrs : Array String := #[]
  let mut seenPaths : Std.HashSet String := {}
  let mut seenRawShas : Std.HashSet String := {}
  let mut seenJsonShas : Std.HashSet String := {}
  let mut seenIds : Std.HashSet String := {}
  for r in reports do
    if seenPaths.contains r.canonPath then
      allErrs := allErrs.push s!"duplicate reader file path: {r.file}"
    seenPaths := seenPaths.insert r.canonPath
    if !r.rawSha.isEmpty then
      if seenRawShas.contains r.rawSha then
        allErrs := allErrs.push s!"duplicate reader report content: {r.file}"
      seenRawShas := seenRawShas.insert r.rawSha
    if !r.jsonSha.isEmpty then
      if seenJsonShas.contains r.jsonSha then
        allErrs := allErrs.push s!"duplicate reader JSON report: {r.file}"
      seenJsonShas := seenJsonShas.insert r.jsonSha
    if let some ident := r.identity? then
      if seenIds.contains ident then
        allErrs := allErrs.push s!"duplicate reader identity: {ident}"
      seenIds := seenIds.insert ident

  let mut shas : Array String := #[]
  let mut totals : List Nat := []
  let mut totalSummaries : Array String := #[]
  let mut gapSummaries : Array String := #[]

  for r in reports do
    for e in r.errors do allErrs := allErrs.push e
    for g in r.gaps do
      if g.state == "closed" then allErrs := allErrs.push s!"{r.file}: closed gap requires a verified disposition @ {g.where_}"
    if let some s := r.treeSha then
      if isHexLower64 s && !shas.contains s then shas := shas.push s
    let tStr ← match r.totalQ with
      | some t => do totals := totals.concat t; pure (fmtQ t)
      | none => pure "?"
    totalSummaries := totalSummaries.push s!"{r.file}={tStr}"
    let openItems := r.gaps.map fun g => g.item ++ (if g.standing then "S" else "")
    let gList := if openItems.isEmpty then "none" else String.intercalate "," openItems.toList
    gapSummaries := gapSummaries.push s!"{r.file}:{r.gaps.size}[{gList}]"
    for g in r.gaps do
      let tag := if g.standing then " [standing]" else ""
      eprintln s!"OPEN_GAP {r.file}: {g.item}{tag} ({g.severity}) @ {g.where_}: {g.what}"

  if shas.size > 1 then
    allErrs := allErrs.push s!"readers disagree on tree_sha256 ({String.intercalate ", " shas.toList})"
  if let some exp := expectedSha? then
    for r in reports do
      if let some s := r.treeSha then
        if s != exp then
          allErrs := allErrs.push s!"{r.file}: tree_sha256 {s} != expected {exp}"

  -- Shared non-standing open gaps ("held by both"; R531 excludes standing items)
  let mut sharedCount := 0
  for i in [:reports.size] do
    for j in [i+1:reports.size] do
      for g1 in reports[i]!.gaps do
        for g2 in reports[j]!.gaps do
          if g1.item != g2.item && samePlace g1.where_ g2.where_ then
            allErrs := allErrs.push s!"unclassified gap pair ({g1.item}, {g2.item}) in {g1.reader} & {g2.reader} @ {g1.where_}"
          if !g1.standing && !g2.standing && g1.item == g2.item && samePlace g1.where_ g2.where_ then
            sharedCount := sharedCount + 1
            allErrs := allErrs.push s!"shared gap ({g1.item}) in {g1.reader} & {g2.reader} @ {g1.where_}"

  let barOk := !totals.isEmpty && totals.length == reports.size && totals.all (· ≥ bookBarQ)
  if !barOk then
    allErrs := allErrs.push s!"one or more reader totals below {fmtQ bookBarQ}"

  for e in allErrs do eprintln e
  let totalsText := String.intercalate ", " totalSummaries.toList
  let gapsText := String.intercalate ", " gapSummaries.toList
  let summary := s!"totals=[{totalsText}]; open_gaps=[{gapsText}]; shared={sharedCount}"
  if allErrs.isEmpty then
    return (.pass, summary)
  else
    return (.fail, summary ++ s!"; errors={allErrs.size}")

def runScore (args : List String) : IO UInt32 := do
  let mut tree? : Option System.FilePath := none
  let mut sha? : Option String := none
  let mut files : Array System.FilePath := #[]
  let mut rest := args
  while !rest.isEmpty do
    match rest with
    | "--tree" :: t :: xs => tree? := some t; rest := xs
    | "--sha" :: s :: xs => sha? := some s; rest := xs
    | a :: xs =>
      if a.startsWith "-" then
        return ← printSummary "score" .badInput s!"unknown option: {a}"
      files := files.push a
      rest := xs
    | [] => break
  if files.isEmpty then
    return ← printSummary "score" .badInput "usage: v1 score [--tree TREE | --sha SHA256] FILE..."
  let expectedSha? ← match tree?, sha? with
    | some _, some _ => return ← printSummary "score" .badInput "pass at most one of --tree and --sha"
    | some t, none =>
      match ← treeSha256 t with
      | .ok s => pure (some s)
      | .error e => return ← printSummary "score" .badInput e
    | none, some s =>
      if !isHexLower64 s then
        return ← printSummary "score" .badInput s!"invalid sha256: {s}"
      pure (some s)
    | none, none => pure none
  let (o, detail) ← scoreFiles files expectedSha?
  printSummary "score" o detail

end V1
