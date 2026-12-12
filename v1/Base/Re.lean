/- Base.Re: more of Python's `re` on Base.Regex's engine (merged once, wave 2b): a constant pattern,
   `re.I` for ASCII letters (with the folds Python's `re.I` adds: dotted and dotless i, long s, the
   Kelvin sign), `re.sub`, and `re.finditer` of a `^`-anchored pattern under `re.M`. From
   commitments_check (`Port.Py.Regex`: `pattern`, `insensitive`, `sub`, `subText`) and lean_digest
   (`Port.Py.Multiline.finditer`; its private `compile` was `const`). -/
import Base.Regex
namespace Base.Regex
open Base

/-- A pattern known to compile (a constant of the program); one that does not is `default`. -/
def const (s : String) : Pattern := (compile (str s)).toOption.getD default

/-- The characters `re.I` lets a literal ASCII letter match. -/
def caseVariants (c : Nat) : Array Nat := Id.run do
  let c := if c >= 65 && c <= 90 then c+32 else c
  if c < 97 || c > 122 then return #[c]
  let mut out := #[c,c-32]
  if c == 105 then out := out ++ #[0x130,0x131]
  if c == 115 then out := out.push 0x17f
  if c == 107 then out := out.push 0x212a
  return out

partial def ignoreCaseRx : Rx → Rx
  | .lit c => .cls false ((caseVariants c).map (fun x => .range x x))
  | .seq xs => .seq (xs.map ignoreCaseRx)
  | .alt xs => .alt (xs.map ignoreCaseRx)
  | .group id x => .group id (ignoreCaseRx x)
  | .rep lo hi g x => .rep lo hi g (ignoreCaseRx x)
  | x => x

/-- `re.compile(s, re.I)` for patterns whose letters are literals. -/
def ignoreCase (s : String) : Pattern :=
  let p := const s
  {p with rx := ignoreCaseRx p.rx}

/-- re.sub for nonempty patterns. Captures come from the original input. -/
def sub (p : Pattern) (s : Str) (f : Match → Str) : Str := Id.run do
  let mut out := #[]
  let mut copied := 0
  let mut i := 0
  while i <= s.size do
    if let some m := matchAt p s i then
      out := out ++ s.extract copied i ++ f m
      copied := m.pos
      if m.pos == i then i := i+1 else i := m.pos
    else i := i+1
  return out ++ s.extract copied s.size

def subText (p : Pattern) (s : Str) (v : String) : Str := sub p s (fun _ => str v)

/-- `finditer` for a nonempty pattern anchored by an initial `^` under `re.M`.
The supplied pattern is the body after that anchor. The input is never sliced:
`\s` may cross line boundaries, captures and `\b` see the original string,
and a successful match consumes later line starts just as Python's iterator does. -/
def finditerMultiline (body : Pattern) (s : Str) : Array (Nat × Match) := Id.run do
  let mut out := #[]
  let mut consumed := 0
  for i in [:s.size+1] do
    if i >= consumed && (i == 0 || s[i-1]? == some 10) then
      if let some m := matchAt body s i then
        out := out.push (i,m)
        consumed := max (i+1) m.pos
  return out
end Base.Regex
