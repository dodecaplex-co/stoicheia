/- Base.IpAddress: `ipaddress.IPv4Address` and `IPv6Address` accept or refuse a text, as CPython
   does (no leading zeros in IPv4, `::` compression and an IPv4 tail in IPv6). From wave 1's
   event_privacy (`Port.Py.IpAddress`). -/
import Base.Core

namespace Base.IpAddress

def isHex (c : Nat) : Bool :=
  (48 ≤ c && c ≤ 57) || (65 ≤ c && c ≤ 70) || (97 ≤ c && c ≤ 102)

def split (s : Str) (sep : Nat) : Array Str := Id.run do
  let mut out := #[]
  let mut begin := 0
  for i in [:s.size] do
    if s[i]! == sep then
      out := out.push (s.extract begin i)
      begin := i + 1
  return out.push (s.extract begin s.size)

def ipv4 (s : Str) : Bool := Id.run do
  let parts := split s 46
  if parts.size != 4 then return false
  for p in parts do
    if p.isEmpty || p.size > 3 || (p.size > 1 && p[0]! == 48) then return false
    let mut v := 0
    for c in p do
      if c < 48 || c > 57 then return false
      v := v * 10 + c - 48
    if v > 255 then return false
  return true

/-- CPython IPv6Address's group-count and compression rules, including IPv4 tails. -/
def ipv6 (s : Str) : Bool := Id.run do
  let mut parts := split s 58
  if parts.size < 3 then return false
  if (parts.back!).contains 46 then
    if !ipv4 parts.back! then return false
    parts := parts.pop.push (str "0") |>.push (str "0")
  if parts.size > 9 then return false
  let mut skip : Option Nat := none
  for i in [1:parts.size-1] do
    if parts[i]!.isEmpty then
      if skip.isSome then return false
      skip := some i
  let mut hi := parts.size
  let mut lo := 0
  if let some idx := skip then
    hi := idx
    lo := parts.size - idx - 1
    if parts[0]!.isEmpty then
      hi := hi - 1
      if hi != 0 then return false
    if parts.back!.isEmpty then
      lo := lo - 1
      if lo != 0 then return false
    if hi + lo ≥ 8 then return false
  else if parts.size != 8 || parts[0]!.isEmpty || parts.back!.isEmpty then return false
  for i in [:hi] do
    let p := parts[i]!
    if p.isEmpty || p.size > 4 || !p.all isHex then return false
  for i in [parts.size-lo:parts.size] do
    let p := parts[i]!
    if p.isEmpty || p.size > 4 || !p.all isHex then return false
  return true

end Base.IpAddress
