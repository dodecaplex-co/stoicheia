import Std

namespace Verify

inductive PatternPart where
  | literal (c : Char) | star | starStar
  deriving Repr, BEq, Inhabited

structure Pattern where
  exclusion : Bool
  parts : Array PatternPart
  deriving Repr, BEq, Inhabited

private def patternParts : List Char → List PatternPart
  | '*' :: '*' :: cs => .starStar :: patternParts cs
  | '*' :: cs => .star :: patternParts cs
  | c :: cs => .literal c :: patternParts cs
  | [] => []

def Pattern.parse (s : String) : Pattern :=
  match s.toList with
  | '!' :: cs => ⟨true, (patternParts cs).toArray⟩
  | cs => ⟨false, (patternParts cs).toArray⟩

/-- Reject literal prefixes before allocating DP rows. Most ownership patterns are
literal paths, and most candidates disagree before the first wildcard. The shared
character array also avoids decoding the same path once per ownership pattern. -/
def Pattern.matchesChars (p : Pattern) (chars : Array Char) : Bool := Id.run do
  let n := chars.size
  let mut offset := 0
  while offset < p.parts.size do
    match p.parts[offset]! with
    | .literal c =>
      if offset >= n || chars[offset]! != c then return false
      offset := offset + 1
    | .star | .starStar => break
  if offset == p.parts.size then return offset == n
  let mut next := (Array.replicate (n+1) false).set! n true
  for i in [:p.parts.size - offset] do
    let part := p.parts[p.parts.size - 1 - i]!
    let mut row := Array.replicate (n+1) false
    for k in [:n + 1 - offset] do
      let j := n - k
      let yes := match part with
        | .literal c => j < n && chars[j]! == c && next[j+1]!
        | .star => next[j]! || (j < n && chars[j]! != '/' && row[j+1]!)
        | .starStar => next[j]! || (j < n && row[j+1]!)
      row := row.set! j yes
    next := row
  return next[offset]!

/-- Whole-path matching; `**` is tokenized before `*`. -/
def Pattern.matches (p : Pattern) (s : String) : Bool :=
  p.matchesChars s.toList.toArray

end Verify
