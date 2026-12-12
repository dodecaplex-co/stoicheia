import Std

namespace Verify

/-- The deliberately limited regex language in V7. -/
inductive Regex where
  | literal (c : Char) | digit | any | start | finish
  | seq (items : List Regex) | alt (items : List Regex)
  | star (body : Regex) | plus (body : Regex) | optional (body : Regex)
  | capture (index : Nat) (body : Regex)
  deriving Repr, Inhabited

structure ViewRegex where
  expr : Regex
  groups : Nat
  deriving Repr, Inhabited

private def asciiDigit (c : Char) : Bool := c >= '0' && c <= '9'
private def alphaNumeric (c : Char) : Bool :=
  asciiDigit c || (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z')

mutual
private partial def parseAlt (cs : List Char) (count : Nat) : Except String (Regex × List Char × Nat) := do
  let (first, rest, n) ← parseSeq cs count
  let mut items := [first]
  let mut rest := rest
  let mut n := n
  while rest.head? == some '|' do
    let (item, tail, k) ← parseSeq rest.tail! n
    items := items ++ [item]
    rest := tail
    n := k
  return (.alt items, rest, n)

private partial def parseSeq (cs : List Char) (count : Nat) : Except String (Regex × List Char × Nat) := do
  let mut items := []
  let mut rest := cs
  let mut n := count
  while !rest.isEmpty && rest.head? != some '|' && rest.head? != some ')' do
    let (item, tail, k) ← parseAtom rest n
    let (item, tail) ← match tail with
      | '*' :: more => pure (Regex.star item, more)
      | '+' :: more => pure (Regex.plus item, more)
      | '?' :: more => pure (Regex.optional item, more)
      | more => pure (item, more)
    items := items ++ [item]
    rest := tail
    n := k
  return (.seq items, rest, n)

private partial def parseAtom (cs : List Char) (count : Nat) : Except String (Regex × List Char × Nat) := do
  match cs with
  | [] => throw "incomplete regex"
  | '(' :: '?' :: ':' :: rest =>
    let (body, tail, n) ← parseAlt rest count
    match tail with
    | ')' :: more => return (body, more, n)
    | _ => throw "unclosed regex group"
  | '(' :: rest =>
    let (body, tail, n) ← parseAlt rest (count+1)
    match tail with
    | ')' :: more => return (.capture count body, more, n)
    | _ => throw "unclosed regex group"
  | '\\' :: 'd' :: rest => return (.digit, rest, count)
  | '\\' :: c :: rest =>
    if alphaNumeric c then throw "unsupported regex escape"
    return (.literal c, rest, count)
  | '\\' :: [] => throw "incomplete regex escape"
  | '.' :: rest => return (.any, rest, count)
  | '^' :: rest => return (.start, rest, count)
  | '$' :: rest => return (.finish, rest, count)
  | c :: rest =>
    if ['[', ']', '{', '}', '*', '+', '?', ')', '|'].contains c then
      throw s!"unsupported regex character: {c}"
    return (.literal c, rest, count)
end

def ViewRegex.parse (s : String) : Except String ViewRegex := do
  let (expr, rest, groups) ← parseAlt s.toList 0
  if !rest.isEmpty then throw "unexpected regex closing group"
  return ⟨expr, groups⟩

private structure MatchState where
  pos : Nat
  captures : Array (Option String)
  deriving Inhabited

mutual
private partial def regexMatches (r : Regex) (chars : Array Char) (s : MatchState) : List MatchState :=
  let step (p : Char → Bool) :=
    if s.pos < chars.size && p chars[s.pos]! then [{s with pos := s.pos + 1}] else []
  match r with
  | .literal c => step (· == c)
  | .digit => step asciiDigit
  | .any => step (· != '\n')
  | .start => if s.pos == 0 then [s] else []
  | .finish => if s.pos == chars.size ||
      (s.pos + 1 == chars.size && chars[s.pos]! == '\n') then [s] else []
  | .seq items => items.foldl (fun states item => states.flatMap (regexMatches item chars)) [s]
  | .alt items => items.flatMap (fun item => regexMatches item chars s)
  | .optional body => regexMatches body chars s ++ [s]
  | .star body => repeatMatches body chars s
  | .plus body => (regexMatches body chars s).flatMap fun next =>
      if next.pos == s.pos then [next] else repeatMatches body chars next
  | .capture i body => (regexMatches body chars s).map fun next =>
      {next with captures := next.captures.set! i (some (String.ofList
        ((chars.toList.drop s.pos).take (next.pos - s.pos))))}

private partial def repeatMatches (body : Regex) (chars : Array Char) (s : MatchState) : List MatchState :=
  (regexMatches body chars s).flatMap (fun next =>
    if next.pos == s.pos then [next] else repeatMatches body chars next) ++ [s]
end

/-- Ordered alternatives and greedy repetition, always anchored at the start. -/
def ViewRegex.matchStart (r : ViewRegex) (path : String) : Option (Array (Option String)) :=
  (regexMatches r.expr path.toList.toArray ⟨0, Array.replicate r.groups none⟩).head?.map (·.captures)

end Verify
