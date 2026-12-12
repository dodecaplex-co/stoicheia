/- Base.Json: CPython's `json.loads` (str and bytes) and `json.dumps`. The reader is wave 1's
   rulings (`Port.Py.Json`); units and event_privacy wrote it twice more. The writer merges units'
   `dump` (ensure_ascii, sort_keys, compact separators) with rulings' `dumps` (the default
   separators, ensure_ascii=False). -/
import Base.Value
import Base.Utf8
namespace Base.Json

def space (c : Nat) : Bool := c == 32 || c == 9 || c == 10 || c == 13

def skip (s : Str) (i : Nat) : Nat := Id.run do
  let mut i := i
  while i < s.size && space s[i]! do i := i + 1
  return i

def invalid : Py α := err "JSONDecodeError"

def digit (c : Nat) : Bool := c >= 48 && c <= 57

def hexVal (c : Nat) : Option Nat :=
  if c >= 48 && c <= 57 then some (c-48)
  else if c >= 65 && c <= 70 then some (c-55)
  else if c >= 97 && c <= 102 then some (c-87)
  else none

def hex4 (s : Str) (i : Nat) : Py Nat := do
  if i + 4 > s.size then invalid
  let mut v := 0
  for j in [i:i+4] do
    match hexVal s[j]! with
    | none => invalid
    | some x => v := v*16+x
  return v

/-- A JSON string starting at the quote `start`: its code points (a `\uD800` escape alone stays
a lone surrogate; a high and a low escape make one code point) and the index after it. -/
def parseString (s : Str) (start : Nat) : Py (Str × Nat) := do
  let mut i := start + 1
  let mut out := #[]
  while i < s.size do
    let c := s[i]!
    i := i + 1
    if c == 34 then return (out, i)
    if c < 32 then invalid
    if c != 92 then out := out.push c
    else
      if i >= s.size then invalid
      let e := s[i]!
      i := i + 1
      let mut v := 0
      if e == 34 || e == 92 || e == 47 then v := e
      else if e == 98 then v := 8
      else if e == 102 then v := 12
      else if e == 110 then v := 10
      else if e == 114 then v := 13
      else if e == 116 then v := 9
      else if e == 117 then
        v ← hex4 s i
        i := i + 4
        if v >= 0xd800 && v <= 0xdbff && i + 6 <= s.size && s[i]! == 92 && s[i+1]! == 117 then
          if let .ok w := hex4 s (i+2) then
            if w >= 0xdc00 && w <= 0xdfff then
              v := 0x10000 + (v - 0xd800)*1024 + w - 0xdc00
              i := i + 6
      else invalid
      out := out.push v
  invalid

/-- A JSON number: an int of any size (more than 4300 digits is CPython's `ValueError`, with its
message), or a float exactly rounded. -/
def parseNumber (s : Str) (start : Nat) : Py (Value × Nat) := do
  let mut i := start
  let negative := s[i]! == 45
  if negative then i := i + 1
  if i >= s.size || !digit s[i]! then invalid
  let first := i
  if s[i]! == 48 then i := i + 1
  else
    while i < s.size && digit s[i]! do i := i + 1
  let mut n := 0
  for j in [first:i] do n := n*10+s[j]!-48
  let mut frac := 0
  let mut isFloat := false
  if i < s.size && s[i]! == 46 then
    isFloat := true
    i := i + 1
    let begin := i
    while i < s.size && digit s[i]! do
      n := n*10+s[i]!-48
      frac := frac + 1
      i := i + 1
    if i == begin then invalid
  let mut exp : Int := 0
  if i < s.size && (s[i]! == 101 || s[i]! == 69) then
    isFloat := true
    i := i + 1
    let mut negExp := false
    if i < s.size && (s[i]! == 43 || s[i]! == 45) then
      negExp := s[i]! == 45
      i := i + 1
    let begin := i
    while i < s.size && digit s[i]! do
      exp := min (Int.ofNat s.size + 1000) (exp*10+Int.ofNat (s[i]!-48))
      i := i + 1
    if i == begin then invalid
    if negExp then exp := -exp
  if isFloat then return (.float (Floats.fromDecimal negative n (exp - Int.ofNat frac)), i)
  if i-first > 4300 then
    valueError s!"Exceeds the limit (4300 digits) for integer string conversion: value has {i-first} digits; use sys.set_int_max_str_digits() to increase the limit"
  let integer := Int.ofNat n
  return (.int (if negative then -integer else integer), i)

def tokenMatches (s : Str) (i : Nat) (t : String) : Bool :=
  let t := str t
  i + t.size <= s.size && (s.extract i (i+t.size)) == t

/-- One JSON value from index `start` (white space first). A repeated key keeps its first place
and its last value. -/
partial def parseValue (s : Str) (start : Nat) : Py (Value × Nat) := do
  let i := skip s start
  if i >= s.size then invalid
  let c := s[i]!
  if c == 34 then
    let (v,j) ← parseString s i
    return (.str v,j)
  if c == 123 then
    let mut vs : Array (Str × Value) := #[]
    let mut j := skip s (i+1)
    if j < s.size && s[j]! == 125 then return (.dict vs,j+1)
    repeat
      if j >= s.size || s[j]! != 34 then invalid
      let (key,k) ← parseString s j
      j := skip s k
      if j >= s.size || s[j]! != 58 then invalid
      let (v,k) ← parseValue s (j+1)
      if let some pos := vs.findIdx? (fun p => p.1 == key) then vs := vs.set! pos (key,v)
      else vs := vs.push (key,v)
      j := skip s k
      if j >= s.size then invalid
      if s[j]! == 125 then return (.dict vs,j+1)
      if s[j]! != 44 then invalid
      j := skip s (j+1)
  if c == 91 then
    let mut vs := #[]
    let mut j := skip s (i+1)
    if j < s.size && s[j]! == 93 then return (.list vs,j+1)
    repeat
      let (v,k) ← parseValue s j
      vs := vs.push v
      j := skip s k
      if j >= s.size then invalid
      if s[j]! == 93 then return (.list vs,j+1)
      if s[j]! != 44 then invalid
      j := j + 1
  for (t,v) in #[("null", Value.null), ("true", .bool true), ("false", .bool false),
      ("NaN", .float (Float.ofBits 0x7ff8000000000000)), ("Infinity", .float (Float.ofBits 0x7ff0000000000000)),
      ("-Infinity", .float (Float.ofBits 0xfff0000000000000))] do
    if tokenMatches s i t then return (v, i+t.length)
  if c == 45 || digit c then return ← parseNumber s i
  invalid

/-- `json.loads(s)` for a `str` (a leading U+FEFF is not JSON). -/
def loads (s : Str) : Py Value := do
  let (v,i) ← parseValue s 0
  if skip s i != s.size then invalid
  return v

/-- `json.loads(b)` for `bytes`: `detect_encoding`, `surrogatepass`, then `loads`. -/
def loadBytes (b : ByteArray) : Py Value := do loads (← Utf8.decodeJson b)

/-- How `json.dumps` is called. -/
structure Opts where
  ascii : Bool := true
  sortKeys : Bool := false
  itemSep : String := ", "
  keySep : String := ": "

/-- `separators=(",", ":")`, ensure_ascii. -/
def compact : Opts := {itemSep := ",", keySep := ":"}

/-- A JSON string literal as `json.dumps` writes it: `"` and `\` escaped, `\b \f \n \r \t`, other
controls as `\u00XX`; with `ascii` everything from DEL up as `\uXXXX` (a surrogate pair above
U+FFFF), lower-case hex. -/
def quote (s : Str) (ascii : Bool := true) : Str := Id.run do
  let mut out := #[34]
  for c in s do
    match c with
    | 34 | 92 => out := out ++ #[92,c]
    | 8 => out := out ++ str "\\b"
    | 9 => out := out ++ str "\\t"
    | 10 => out := out ++ str "\\n"
    | 12 => out := out ++ str "\\f"
    | 13 => out := out ++ str "\\r"
    | _ =>
      if c < 32 || (ascii && c >= 127) then
        if c <= 0xffff then out := out ++ str "\\u" ++ hex c 4
        else
          let c := c-0x10000
          out := out ++ str "\\u" ++ hex (0xd800+c/1024) 4 ++ str "\\u" ++ hex (0xdc00+c%1024) 4
      else out := out.push c
  return out.push 34

/-- `json.dumps(v, ...)` as code points (a lone surrogate survives until encoding). -/
partial def dump (v : Value) (o : Opts := {}) : Str := Id.run do
  match v with
  | .null => return str "null"
  | .bool b => return str (if b then "true" else "false")
  | .int n => return str (toString n)
  | .float f => return str (Floats.repr f true)
  | .str s => return quote s o.ascii
  | .list a =>
    let mut out := #[91]
    for i in [:a.size] do
      if i != 0 then out := out ++ str o.itemSep
      out := out ++ dump a[i]! o
    return out.push 93
  | .dict d =>
    let d := if o.sortKeys then d.qsort (fun a b => strLT a.1 b.1) else d
    let mut out := #[123]
    for i in [:d.size] do
      if i != 0 then out := out ++ str o.itemSep
      out := out ++ quote d[i]!.1 o.ascii ++ str o.keySep ++ dump d[i]!.2 o
    return out.push 125

/-- `json.dumps(v, ...).encode('utf-8')` (`UnicodeEncodeError` on a lone surrogate). -/
def dumpBytes (v : Value) (o : Opts := {}) : Py ByteArray := Utf8.encode (dump v o)

end Base.Json
