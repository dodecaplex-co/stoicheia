import Links.UnicodeData

namespace Links
set_option maxRecDepth 10000

inductive ReadFailure where
  | missing | isDirectory | notDirectory | permission | invalidUtf8
  | value | runtime | os
  deriving Repr, BEq, Inhabited

def ReadFailure.className : ReadFailure → String
  | .missing => "FileNotFoundError"
  | .isDirectory => "IsADirectoryError"
  | .notDirectory => "NotADirectoryError"
  | .permission => "PermissionError"
  | .invalidUtf8 => "UnicodeDecodeError"
  | .value => "ValueError"
  | .runtime => "RuntimeError"
  | .os => "OSError"

abbrev Chars := Array Char

def chars (s : String) : Chars := s.toList.toArray

def slice (a : Chars) (i j : Nat) : String := String.ofList (a.extract i j).toList

def inRanges (a : Array (Nat × Nat)) (c : Char) : Bool := Id.run do
  let n := c.toNat
  let mut lo := 0
  let mut hi := a.size
  while lo < hi do
    let mid := (lo + hi) / 2
    let (start, stop) := a[mid]!
    if n < start then hi := mid
    else if n > stop then lo := mid + 1
    else return true
  return false

def space (c : Char) : Bool :=
  if c.toNat < 128 then (c >= '\t' && c <= '\r') || (c.toNat >= 28 && c.toNat <= 32)
  else inRanges UnicodeData.whitespace c

def asciiAlpha (c : Char) : Bool := (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z')
def asciiDigit (c : Char) : Bool := c >= '0' && c <= '9'
def asciiSpace (c : Char) : Bool := c == ' ' || c == '\t'
def word (c : Char) : Bool :=
  if c.toNat < 128 then asciiAlpha c || asciiDigit c || c == '_'
  else inRanges UnicodeData.word c

def decimal (c : Char) : Bool :=
  if c.toNat < 128 then asciiDigit c else inRanges UnicodeData.decimal c

def skip (a : Chars) (i : Nat) (p : Char → Bool) : Nat := Id.run do
  let mut j := i
  while j < a.size && p a[j]! do j := j + 1
  return j

def strip (s : String) : String := Id.run do
  let a := chars s
  let i := skip a 0 space
  let mut j := a.size
  while j > i && space a[j-1]! do j := j-1
  return slice a i j

def matchAt (a : Chars) (i : Nat) (b : Chars) : Bool := Id.run do
  if i + b.size > a.size then return false
  for k in [:b.size] do
    if a[i+k]! != b[k]! then return false
  return true

def findChars (a : Chars) (b : Chars) (start : Nat) : Option Nat := Id.run do
  let mut i := start
  while i + b.size <= a.size do
    if matchAt a i b then return some i
    i := i + 1
  return none

def lower (s : String) : String := Id.run do
  let a := chars s
  let mut out := ""
  let mut before := false
  for i in [:a.size] do
    let c := a[i]!
    if c == 'Σ' then
      let mut j := i + 1
      while j < a.size && inRanges UnicodeData.case_ignorable a[j]! do j := j + 1
      let after := j < a.size && inRanges UnicodeData.cased a[j]!
      out := out.push (if before && !after then 'ς' else 'σ')
    else if c >= 'A' && c <= 'Z' then out := out.push (Char.ofNat (c.toNat + 32))
    else out := out ++ (UnicodeData.lower[c.toNat]?.getD (String.singleton c))
    if !inRanges UnicodeData.case_ignorable c then
      before := inRanges UnicodeData.cased c
  return out

def hexDigit (c : Char) : Option Nat :=
  if asciiDigit c then some (c.toNat - 48)
  else if c >= 'a' && c <= 'f' then some (c.toNat - 87)
  else if c >= 'A' && c <= 'F' then some (c.toNat - 55)
  else none

/-- Python's replacement decoder consumes a valid prefix of an invalid sequence once. -/
def utf8Replace (b : ByteArray) : String := Id.run do
  let mut out := ""
  let mut i := 0
  while i < b.size do
    let n := b[i]!.toNat
    if n < 128 then
      out := out.push (Char.ofNat n)
      i := i+1
    else
      let len := if n >= 194 && n <= 223 then 2 else if n >= 224 && n <= 239 then 3 else if n >= 240 && n <= 244 then 4 else 0
      if len == 0 then
        out := out.push '�'
        i := i+1
      else
        let mut value := n % (2^(7-len))
        let mut k := 1
        while k < len && i+k < b.size do
          let v := b[i+k]!.toNat
          let valid := v >= 128 && v <= 191 &&
            (k != 1 || ((n != 224 || v >= 160) && (n != 237 || v <= 159) &&
              (n != 240 || v >= 144) && (n != 244 || v <= 143)))
          if !valid then break
          value := value*64 + v-128
          k := k+1
        out := out.push (if k == len then Char.ofNat value else '�')
        i := i+k
  return out

def percentDecode (s : String) : String := Id.run do
  if !s.contains '%' then return s
  let a := s.toUTF8
  let mut out := ByteArray.emptyWithCapacity a.size
  let mut i := 0
  while i < a.size do
    if a[i]! == 37 && i+2 < a.size then
      match hexDigit (Char.ofNat a[i+1]!.toNat), hexDigit (Char.ofNat a[i+2]!.toNat) with
      | some x, some y =>
        out := out.push (UInt8.ofNat (x*16+y))
        i := i+3
        continue
      | _, _ => pure ()
    out := out.push a[i]!
    i := i+1
  return utf8Replace out

/-- HTML5 numeric syntax is ASCII; named candidates have Python html's 32-char bound. -/
def htmlUnescape (s : String) : Except ReadFailure String := do
  if !s.contains '&' then return s
  let a := chars s
  let mut out := ""
  let mut i := 0
  while i < a.size do
    if a[i]! != '&' then
      out := out.push a[i]!
      i := i+1
      continue
    if i+1 < a.size && a[i+1]! == '#' then
      let isHex := i+2 < a.size && (a[i+2]! == 'x' || a[i+2]! == 'X')
      let start := i + (if isHex then 3 else 2)
      let stop := skip a start (if isHex then fun c => (hexDigit c).isSome else asciiDigit)
      if stop > start then
        if !isHex && stop-start > 4300 then throw .value
        let mut n := 0
        for k in [start:stop] do
          -- Values above Unicode's maximum need no further precision.
          n := min 1114112 (n*(if isHex then 16 else 10) + (hexDigit a[k]!).getD 0)
        let replacement := if n > 1114111 || (n >= 55296 && n <= 57343) then "�"
          else (UnicodeData.numeric_html_overrides[n]?).getD (String.singleton (Char.ofNat n))
        out := out ++ replacement
        i := stop + (if stop < a.size && a[stop]! == ';' then 1 else 0)
        continue
    else
      let start := i+1
      let mut stop := start
      while stop < a.size && stop-start < 32 &&
        !(a[stop]! == '\t' || a[stop]! == '\n' || a[stop]! == '\x0c' || a[stop]! == ' ' ||
          a[stop]! == '<' || a[stop]! == '&' || a[stop]! == '#' || a[stop]! == ';') do
        stop := stop+1
      if stop > start then
        if stop < a.size && a[stop]! == ';' then stop := stop+1
        let mut k := stop
        let mut found := false
        while k > start do
          if let some replacement := UnicodeData.html5[slice a start k]? then
            out := out ++ replacement ++ slice a k stop
            i := stop
            found := true
            break
          k := k-1
        if found then continue
        out := out ++ slice a i stop
        i := stop
        continue
    out := out.push '&'
    i := i+1
  return out

def universalNewlines (s : String) : String := (s.replace "\r\n" "\n").replace "\r" "\n"
def decodeText (b : ByteArray) : Except ReadFailure String :=
  match String.fromUTF8? b with
  | none => .error .invalidUtf8
  | some s => .ok (universalNewlines s)

def hexFixed (n width : Nat) : String := Id.run do
  let mut n := n
  let mut acc := []
  for _ in [:width] do
    acc := ("0123456789abcdef".toList.toArray[n%16]!) :: acc
    n := n / 16
  return String.ofList acc

def pythonRepr (s : String) : String := Id.run do
  let q := if s.contains '\'' && !s.contains '"' then '"' else '\''
  let mut out := String.singleton q
  for c in s.toList do
    if c == q || c == '\\' then out := out.push '\\' |>.push c
    else if c == '\t' then out := out ++ "\\t"
    else if c == '\n' then out := out ++ "\\n"
    else if c == '\r' then out := out ++ "\\r"
    else if inRanges UnicodeData.printable c then out := out.push c
    else if c.toNat <= 255 then out := out ++ "\\x" ++ hexFixed c.toNat 2
    else if c.toNat <= 65535 then out := out ++ "\\u" ++ hexFixed c.toNat 4
    else out := out ++ "\\U" ++ hexFixed c.toNat 8
  return out.push q
end Links
