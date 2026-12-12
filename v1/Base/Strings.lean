/- Base.Strings: Python's `str` methods that wave 2's four ports each wrote (merged once, wave 2b).
   From line_tree `Port.Py.Strings` (split, join, strip, starts, ends, splitlines, universal,
   collapse), commitments_check `Port.Py.Text` (replace; its split, strip, starts, splitlines and
   universal were the same functions), board `Port.Py.splitlines` (the same) and lean_digest
   `Port.Py.splitlines` (keepends) and `Port.Py.universalNewlines` (the same as `universal`). -/
import Base.Core
import Base.Unicode
namespace Base.Strings
open Base

/-- `sep.join(xs)`. -/
def join (sep : Str) (xs : Array Str) : Str := Id.run do
  let mut out := #[]
  for i in [:xs.size] do
    if i != 0 then out := out ++ sep
    out := out ++ xs[i]!
  return out

/-- `s.split(chr(c))`. -/
def split (s : Str) (c : Nat) : Array Str := Id.run do
  let mut out := #[]
  let mut start := 0
  for i in [:s.size] do
    if s[i]! == c then
      out := out.push (s.extract start i)
      start := i+1
  return out.push (s.extract start s.size)

/-- `s.strip(chars)` for the characters where `p` holds. -/
def stripBy (s : Str) (p : Nat → Bool) : Str := Id.run do
  let mut a := 0
  let mut b := s.size
  while a < b && p s[a]! do a := a+1
  while a < b && p s[b-1]! do b := b-1
  return s.extract a b

/-- `s.strip()`, with Python's Unicode white space. -/
def strip (s : Str) : Str := stripBy s Unicode.isspace

/-- `s.startswith(leading)`. -/
def starts (s leading : Str) : Bool := s.extract 0 leading.size == leading

/-- `s.endswith(suffix)`. -/
def ends (s suffix : Str) : Bool := s.size >= suffix.size && s.extract (s.size-suffix.size) s.size == suffix

/-- `s.replace(old, new)` for a nonempty `old`. -/
def replace (s old new : Str) : Str := Id.run do
  let mut out := #[]
  let mut i := 0
  while i < s.size do
    if !old.isEmpty && s.extract i (i+old.size) == old then
      out := out ++ new
      i := i+old.size
    else
      out := out.push s[i]!
      i := i+1
  return out

/-- A line boundary of `str.splitlines`: LF, CR, VT, FF, FS, GS, RS, NEL, LS, PS (CRLF is one). -/
def lineBreak (c : Nat) : Bool :=
  c == 10 || c == 13 || c == 11 || c == 12 || (c >= 0x1c && c <= 0x1e) || c == 0x85 || c == 0x2028 || c == 0x2029

/-- Python `str.splitlines()`, including all Unicode line boundaries, with no final empty line. -/
def splitlines (s : Str) : Array Str := Id.run do
  let mut out := #[]
  let mut start := 0
  let mut i := 0
  while i < s.size do
    let c := s[i]!
    if lineBreak c then
      out := out.push (s.extract start i)
      i := i+1
      if c == 13 && s[i]? == some 10 then i := i+1
      start := i
    else i := i+1
  if start < s.size then out := out.push (s.extract start s.size)
  return out

/-- Python `str.splitlines(keepends=True)`. -/
def splitlinesKeep (s : Str) : Array Str := Id.run do
  let mut out := #[]
  let mut start := 0
  let mut i := 0
  while i < s.size do
    let c := s[i]!
    if lineBreak c then
      i := i + 1
      if c == 13 && s[i]? == some 10 then i := i + 1
      out := out.push (s.extract start i)
      start := i
    else i := i + 1
  if start < s.size then out := out.push (s.extract start s.size)
  return out

/-- Universal newlines of a Python text file on an already decoded string (`\r\n` and `\r`
become `\n`; unlike splitlines, only CR and LF). -/
def universal (s : Str) : Str := Id.run do
  let mut out := #[]
  let mut i := 0
  while i < s.size do
    let c := s[i]!
    out := out.push (if c == 13 then 10 else c)
    i := i+1
    if c == 13 && s[i]? == some 10 then i := i+1
  return out

/-- `" ".join(s.split())`, with Python's Unicode white space. -/
def collapse (s : Str) : Str := Id.run do
  let mut out := #[]
  let mut space := false
  for c in s do
    if Unicode.isspace c then space := !out.isEmpty
    else
      if space then out := out.push 32
      out := out.push c
      space := false
  return out
end Base.Strings
