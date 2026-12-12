import Std
/- Base.Core: a Python `str`, Python's exceptions as values, hex digits.
   Merged from wave 1 (units `Port.Py.Value`, rulings `Port.Py.Basic`, event_privacy `Port.Py.Bytes`). -/
namespace Base

/-- A Python `str`: an array of code points. Lone surrogates are allowed (a Lean `String` cannot
hold them), so keep Python text as `Str` until it is encoded. -/
abbrev Str := Array Nat

def str (s : String) : Str := s.toList.toArray.map Char.toNat

/-- A `Str` as a Lean `String`. A lone surrogate becomes U+0000 (`Char.ofNat`): use only on text
known to hold none, or encode with `Utf8.encode` first. -/
def text (s : Str) : String := String.ofList (s.toList.map Char.ofNat)

/-- Python's `<` on two `str`: code point by code point, then length. -/
def strLT (a b : Str) : Bool := Id.run do
  for i in [:min a.size b.size] do
    if a[i]! != b[i]! then return a[i]! < b[i]!
  return a.size < b.size

/-- `s` contains `t` (Python's `t in s` on two `str`). -/
def strContains (s t : Str) : Bool := Id.run do
  if s.size < t.size then return false
  for i in [:s.size-t.size+1] do
    if s.extract i (i+t.size) == t then return true
  return false

/-- A Python exception: its class name and, for a module's own message, the message. A message is
kept only where a judge compares it (the module's own errors and a plain `ValueError` where the
driver prints it); otherwise only the class is compared. -/
structure Error where
  name : String
  message : Option Str := none
  deriving Inhabited, BEq

/-- A Python computation: a value or the exception it raises. -/
abbrev Py := Except Error

def err (name : String) : Py α := .error ⟨name, none⟩
def failMsg (name : String) (msg : Str) : Py α := .error ⟨name, some msg⟩
def valueError (msg : String) : Py α := .error ⟨"ValueError", some (str msg)⟩

/-- The message as text ("" when there is none). -/
def Error.text (e : Error) : String := Base.text (e.message.getD #[])
/-- The same error without its message (for a judge that compares only the class). -/
def Error.bare (e : Error) : Error := ⟨e.name, none⟩

/-- `n` as exactly `width` lower-case hex digits. -/
def hexDigits (n width : Nat) : String := Id.run do
  let mut v := n
  let mut cs := []
  for _ in [:width] do
    cs := ("0123456789abcdef".toList[v % 16]!) :: cs
    v := v / 16
  return String.ofList cs

def hex (n width : Nat) : Str := str (hexDigits n width)

end Base
