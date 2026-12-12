/- Base.Utf8: CPython's UTF-8 codec (strict and `surrogatepass`, whole and incremental) and
   `json.detect_encoding`. From wave 1's rulings (`Port.Py.Basic`), which units and
   event_privacy each wrote again. -/
import Base.Core
namespace Base.Utf8

def appendUtf8 (out : ByteArray) (c : Nat) : ByteArray := Id.run do
  let mut out := out
  if c < 0x80 then out := out.push c.toUInt8
  else if c < 0x800 then
    out := (out.push (0xc0 + c / 64).toUInt8).push (0x80 + c % 64).toUInt8
  else if c < 0x10000 then
    out := ((out.push (0xe0 + c / 4096).toUInt8).push (0x80 + c / 64 % 64).toUInt8).push (0x80 + c % 64).toUInt8
  else
    out := (((out.push (0xf0 + c / 262144).toUInt8).push (0x80 + c / 4096 % 64).toUInt8).push (0x80 + c / 64 % 64).toUInt8).push (0x80 + c % 64).toUInt8
  return out

/-- `s.encode('utf-8')`: a lone surrogate raises `UnicodeEncodeError`. -/
def encode (s : Str) : Py ByteArray := do
  let mut out := ByteArray.empty
  for c in s do
    if c >= 0xd800 && c <= 0xdfff then err "UnicodeEncodeError"
    out := appendUtf8 out c
  return out

/-- `b.decode('utf-8')` (strict), or with `errors='surrogatepass'`. -/
def decode (b : ByteArray) (surrogatepass : Bool := false) : Py Str := do
  let mut out := #[]
  let mut i := 0
  while i < b.size do
    let x := b[i]!.toNat
    let (n, init, low) := if x < 0x80 then (1, x, 0)
      else if x >= 0xc2 && x <= 0xdf then (2, x - 0xc0, 0x80)
      else if x >= 0xe0 && x <= 0xef then (3, x - 0xe0, 0x800)
      else if x >= 0xf0 && x <= 0xf4 then (4, x - 0xf0, 0x10000)
      else (0, 0, 0)
    if n == 0 || i + n > b.size then err "UnicodeDecodeError"
    let mut c := init
    for k in [1:n] do
      let x := b[i+k]!.toNat
      if x < 0x80 || x > 0xbf then err "UnicodeDecodeError"
      c := c * 64 + x - 0x80
    if c < low || c > 0x10ffff || (!surrogatepass && c >= 0xd800 && c <= 0xdfff) then
      err "UnicodeDecodeError"
    out := out.push c
    i := i + n
  return out

/-- An incremental strict UTF-8 decoder (as `TextIOWrapper` uses one): the decoded text and the
bytes of an incomplete final sequence, kept for the next read. Available continuation bytes are
validated before a truncated sequence is buffered: an already invalid second byte fails now. -/
def decodeIncremental (b : ByteArray) (final : Bool) : Py (Str × ByteArray) := do
  let mut out := #[]
  let mut i := 0
  while i < b.size do
    let x := b[i]!.toNat
    let (n, init) := if x < 0x80 then (1, x)
      else if x >= 0xc2 && x <= 0xdf then (2, x - 0xc0)
      else if x >= 0xe0 && x <= 0xef then (3, x - 0xe0)
      else if x >= 0xf0 && x <= 0xf4 then (4, x - 0xf0)
      else (0, 0)
    if n == 0 then err "UnicodeDecodeError"
    let mut c := init
    for k in [1:min n (b.size-i)] do
      let y := b[i+k]!.toNat
      if y < 0x80 || y > 0xbf then err "UnicodeDecodeError"
      if k == 1 && ((x == 0xe0 && y < 0xa0) ||
          (x == 0xf0 && y < 0x90) || (x == 0xf4 && y >= 0x90)) then err "UnicodeDecodeError"
      c := c*64 + y - 0x80
    if i+n > b.size then
      if final then err "UnicodeDecodeError"
      return (out, b.extract i b.size)
    if c >= 0xd800 && c <= 0xdfff then err "UnicodeDecodeError"
    out := out.push c
    i := i+n
  return (out, ByteArray.empty)

/-- What `json.loads(bytes)` decodes: `json.detect_encoding` (UTF-32 and UTF-16 by BOM or by the
pattern of zero bytes, a UTF-8 BOM skipped), then the codec with `surrogatepass`. -/
def decodeJson (b : ByteArray) : Py Str := do
  let get (i : Nat) := b[i]!.toNat
  let mut width := 1
  let mut little := false
  let mut offset := 0
  if b.size >= 4 && ((get 0 == 0 && get 1 == 0 && get 2 == 0xfe && get 3 == 0xff) ||
      (get 0 == 0xff && get 1 == 0xfe && get 2 == 0 && get 3 == 0)) then
    width := 4; little := get 0 == 0xff; offset := 4
  else if b.size >= 2 && ((get 0 == 0xfe && get 1 == 0xff) || (get 0 == 0xff && get 1 == 0xfe)) then
    width := 2; little := get 0 == 0xff; offset := 2
  else if b.size >= 3 && get 0 == 0xef && get 1 == 0xbb && get 2 == 0xbf then offset := 3
  else if b.size >= 4 then
    if get 0 == 0 then
      width := if get 1 == 0 then 4 else 2
    else if get 1 == 0 then
      width := if get 2 == 0 && get 3 == 0 then 4 else 2
      little := true
  else if b.size == 2 then
    if get 0 == 0 then width := 2
    else if get 1 == 0 then width := 2; little := true
  if width == 1 then return ← decode (b.extract offset b.size) true
  if (b.size - offset) % width != 0 then err "UnicodeDecodeError"
  let mut units : Array Nat := #[]
  let mut i := offset
  while i < b.size do
    let mut c := 0
    for k in [:width] do
      let idx := if little then i + width - 1 - k else i + k
      c := c * 256 + get idx
    if c > 0x10ffff then err "UnicodeDecodeError"
    units := units.push c
    i := i + width
  if width == 4 then return units
  let mut out := #[]
  let mut j := 0
  while j < units.size do
    let c := units[j]!
    if c >= 0xd800 && c <= 0xdbff && j + 1 < units.size && units[j+1]! >= 0xdc00 && units[j+1]! <= 0xdfff then
      out := out.push (0x10000 + (c - 0xd800) * 1024 + units[j+1]! - 0xdc00)
      j := j + 2
    else
      out := out.push c
      j := j + 1
  return out

end Base.Utf8
