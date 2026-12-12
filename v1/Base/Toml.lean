/- Base.Toml: CPython's tomllib (TOML 1.0, its statement and namespace rules). From commitments_check
   (`Port.Py.Toml`), merged once (wave 2b). Dates are opaque hashable scalars. -/
import Base.Strings
import Base.Re
import Base.Json
namespace Base.Toml
open Base
abbrev Key := Array Str
private def bad : Py α := err "TOMLDecodeError"
structure Input where
  s : Str
  i : Nat := 0
abbrev Parser := StateT Input Py
private def invalid : Parser α := throw ⟨"TOMLDecodeError",none⟩
private def peek : Parser Nat := do return (← get).s[(← get).i]?.getD 0xffffffff
private def take : Parser Nat := do
  let c ← peek
  modify fun p => {p with i := p.i+1}
  return c
private def advance (n : Nat := 1) : Parser Unit := modify fun p => {p with i := p.i+n}
private def hasToken (t : String) : Parser Bool := do
  let p ← get
  return Json.tokenMatches p.s p.i t
private def ws : Parser Unit := do
  while (← peek) == 32 || (← peek) == 9 do advance
private def ctrl (c : Nat) (multi : Bool := false) : Bool :=
  (c < 32 || c == 127) && c != 9 && !(multi && c == 10)
private def comment : Parser Unit := do
  if (← peek) == 35 then
    advance
    while (← peek) != 10 && (← peek) != 0xffffffff do
      if ctrl (← take) then invalid
private def arrayWs : Parser Unit := do
  repeat
    let old := (← get).i
    while [32,9,10].contains (← peek) do advance
    comment
    if (← get).i == old then break

private def stringValue (allowMulti : Bool) : Parser Str := do
  let q ← take
  let multi ← if allowMulti then hasToken (if q == 34 then "\"\"" else "''") else pure false
  if multi then
    advance 2
    if (← peek) == 10 then advance
  let mut out := #[]
  repeat
    let c ← take
    if c == 0xffffffff then invalid
    if c == q then
      if !multi then return out
      if (← hasToken (if q == 34 then "\"\"" else "''")) then
        advance 2
        for _ in [:2] do
          if (← peek) == q then advance; out := out.push q
        return out
      out := out.push c
    else if q == 34 && c == 92 then
      let e ← take
      if multi && [32,9,10].contains e then
        if e != 10 then
          ws
          if (← take) != 10 then invalid
        while [32,9,10].contains (← peek) do advance
      else if e == 117 || e == 85 then
        let mut cp := 0
        for _ in [:if e == 117 then 4 else 8] do
          let some d := Json.hexVal (← take) | invalid
          cp := cp*16+d
        if cp > 0x10ffff || (cp >= 0xd800 && cp <= 0xdfff) then invalid
        out := out.push cp
      else
        let cp := match e with
          | 98 => some 8 | 116 => some 9 | 110 => some 10 | 102 => some 12
          | 114 => some 13 | 34 => some 34 | 92 => some 92 | _ => none
        let some cp := cp | invalid
        out := out.push cp
    else
      if ctrl c multi then invalid
      out := out.push c
  return out

private def bare (c : Nat) : Bool :=
  (65 <= c && c <= 90) || (97 <= c && c <= 122) || (48 <= c && c <= 57) || c == 45 || c == 95
private def keyPart : Parser Str := do
  if (← peek) == 34 || (← peek) == 39 then return ← stringValue false
  if !bare (← peek) then invalid
  let start := (← get).i
  while bare (← peek) do advance
  return (← get).s.extract start (← get).i
private def kParser : Parser Key := do
  let mut out := #[(← keyPart)]
  ws
  while (← peek) == 46 do
    advance
    ws
    out := out.push (← keyPart)
    ws
  return out

/-- Traverse the last table of an array of tables, exactly as NestedDict does. -/
private partial def nest (v : Value) (ks : List Str) (f : Array (Str × Value) → Py (Array (Str × Value)))
    (accessLists : Bool := true) : Py Value := do
  let .dict d := v | bad
  match ks with
  | [] => return .dict (← f d)
  | k::rest =>
    let old := (lookup d k).getD (.dict #[])
    let next ← match old with
      | .list a =>
        if !accessLists || a.isEmpty then bad else
        pure (.list (a.set! (a.size-1) (← nest a[a.size-1]! rest f accessLists)))
      | _ => nest old rest f accessLists
    return .dict (put d k next)

private def insert (v : Value) (k : Key) (x : Value) (accessLists : Bool := true) : Py Value :=
  nest v (k.extract 0 (k.size-1)).toList (fun d => do
    if (lookup d k[k.size-1]!).isSome then bad
    return put d k[k.size-1]! x) accessLists
private def isPrefix (a b : Key) : Bool := b.extract 0 a.size == a
private def frozen (paths : Array Key) (k : Key) : Bool := paths.any (isPrefix · k)
private def container : Value → Bool | .dict _ | .list _ => true | _ => false

private def numberPat := Regex.const "0(?:x[0-9A-Fa-f](?:_?[0-9A-Fa-f])*|b[01](?:_?[01])*|o[0-7](?:_?[0-7])*)|[+-]?(?:0|[1-9](?:_?[0-9])*)(?:\\.[0-9](?:_?[0-9])*)?(?:[eE][+-]?[0-9](?:_?[0-9])*)?"
private def timePat := Regex.const "([01][0-9]|2[0-3]):([0-5][0-9]):([0-5][0-9])(?:\\.([0-9]{1,6})[0-9]*)?"
private def datePat := Regex.const "([0-9]{4})-(0[1-9]|1[0-2])-(0[1-9]|[12][0-9]|3[01])(?:[Tt ]([01][0-9]|2[0-3]):([0-5][0-9]):([0-5][0-9])(?:\\.([0-9]{1,6})[0-9]*)?(?:([Zz])|([+-])([01][0-9]|2[0-3]):([0-5][0-9]))?)?"
private def natOf (s : Str) : Nat := s.foldl (fun a c => a*10+c-48) 0

private def numberValue (s : Str) : Py Value := do
  let s := s.filter (· != 95)
  if s.size > 2 && s[0]! == 48 && [120,111,98].contains s[1]! then
    let base := if s[1]! == 120 then 16 else if s[1]! == 111 then 8 else 2
    let n := (s.extract 2 s.size).foldl (fun a c => a*base+(Json.hexVal c).getD 0) 0
    return .int (Int.ofNat n)
  let s := if s[0]? == some 43 then s.extract 1 s.size else s
  match Json.parseNumber s 0 with
  | .ok (v,_) => return v
  | .error e => .error e.bare

mutual
private partial def pair : Parser (Key × Value) := do
  let k ← kParser
  if (← take) != 61 then invalid
  ws
  return (k, ← value)
private partial def value : Parser Value := do
  let c ← peek
  if c == 34 || c == 39 then return .str (← stringValue true)
  if (← hasToken "true") then advance 4; return .bool true
  if (← hasToken "false") then advance 5; return .bool false
  if c == 91 then
    advance
    arrayWs
    let mut xs := #[]
    if (← peek) == 93 then advance; return .list xs
    repeat
      xs := xs.push (← value)
      arrayWs
      if (← peek) == 93 then advance; return .list xs
      if (← take) != 44 then invalid
      arrayWs
      if (← peek) == 93 then advance; return .list xs
  if c == 123 then
    advance
    ws
    let mut d := Value.dict #[]
    let mut froz : Array Key := #[]
    if (← peek) == 125 then advance; return d
    repeat
      let (k,v) ← pair
      if frozen froz k then invalid
      d ← insert d k v false
      ws
      if (← peek) == 125 then advance; return d
      if (← take) != 44 then invalid
      if container v then froz := froz.push k
      ws
  let p ← get
  if let some m := Base.Regex.matchAt datePat p.s p.i then
    let y := natOf (m.caps[0]!.getD #[])
    let month := natOf (m.caps[1]!.getD #[])
    let day := natOf (m.caps[2]!.getD #[])
    let days := if month == 2 then (if y % 4 == 0 && (y % 100 != 0 || y % 400 == 0) then 29 else 28)
      else if [4,6,9,11].contains month then 30 else 31
    if y == 0 || day > days then invalid
    modify fun p => {p with i := m.pos}
    return .null
  if let some m := Base.Regex.matchAt timePat p.s p.i then
    modify fun p => {p with i := m.pos}
    return .null
  if let some m := Base.Regex.matchAt numberPat p.s p.i then
    let n ← numberValue (p.s.extract p.i m.pos)
    modify fun p => {p with i := m.pos}
    return n
  for t in #["inf","nan","-inf","+inf","-nan","+nan"] do
    if (← hasToken t) then
      advance t.length
      return .float (if t.endsWith "nan" then Float.ofBits 0x7ff8000000000000
        else if t.startsWith "-" then Float.ofBits 0xfff0000000000000 else Float.ofBits 0x7ff0000000000000)
  invalid
end

private def document : Parser Value := do
  let mut doc := Value.dict #[]
  let mut header : Key := #[]
  let mut explicit : Array Key := #[]
  let mut pending : Array Key := #[]
  let mut froz : Array Key := #[]
  repeat
    ws
    if (← peek) == 0xffffffff then return doc
    if (← peek) == 10 then advance; continue
    if (← peek) == 91 then
      advance
      let arr := (← peek) == 91
      if arr then advance
      ws
      let k ← kParser
      explicit := explicit ++ pending
      pending := #[]
      if frozen froz k || (!arr && explicit.contains k) then invalid
      if arr then
        explicit := explicit.filter (fun p => !isPrefix k p)
        froz := froz.filter (fun p => !isPrefix k p)
        doc ← nest doc (k.extract 0 (k.size-1)).toList (fun d => do
          let stem := k[k.size-1]!
          let old := (lookup d stem).getD (.list #[])
          let .list a := old | bad
          return put d stem (.list (a.push (.dict #[]))))
      else doc ← nest doc k.toList pure
      explicit := explicit.push k
      if (← take) != 93 then invalid
      if arr then
        if (← take) != 93 then invalid
      header := k
      ws
    else if (← peek) != 35 then
      let (k,v) ← pair
      for i in [1:k.size] do
        let path := header ++ k.extract 0 i
        if explicit.contains path then invalid
        pending := pending.push path
      if frozen froz (header ++ k.extract 0 (k.size-1)) then invalid
      doc ← insert doc (header ++ k) v
      if container v then froz := froz.push (header ++ k)
      ws
    comment
    if (← peek) == 0xffffffff then return doc
    if (← take) != 10 then invalid
  return doc

def loads (s : Str) : Py Value := do
  let (v,_) ← document.run {s := Strings.replace s #[13,10] #[10]}
  return v

def load (b : ByteArray) : Py Value := do loads (← Utf8.decode b)
end Base.Toml
