/- Base.Regex: Python's `re` for the subset the views use, with its backtracking (leftmost
   alternative first, greedy or lazy repeats, the captures Python gives). From wave 1's units
   (`Port.Py.Regex`); `matchAt`, `search` and `fullmatch` added on the same engine. -/
import Base.Unicode
namespace Base.Regex

inductive ClassItem where
  | range (lo hi : Nat)
  | category (c : Nat) (neg : Bool)
  deriving Inhabited
inductive Rx where
  | empty
  | lit (c : Nat)
  | litCI (c : Nat)
  | dot
  | dotAll
  | cls (neg : Bool) (items : Array ClassItem)
  | clsCI (neg : Bool) (items : Array ClassItem)
  | bol
  | bolM
  | eol (strict : Bool)
  | eolM
  | boundary (neg : Bool)
  | lookahead (neg : Bool) (x : Rx)
  | seq (xs : Array Rx)
  | alt (xs : Array Rx)
  | group (id : Nat) (x : Rx)
  | rep (lo : Nat) (hi : Option Nat) (greedy : Bool) (x : Rx)
  deriving Inhabited
structure Pattern where
  rx : Rx
  groups : Nat
  deriving Inhabited
structure Input where
  s : Str
  i : Nat := 0
  groups : Nat := 0
  ignoreCase : Bool := false
  dotAll : Bool := false
  multiline : Bool := false
abbrev Parser := StateT Input Py
private def bad : Parser α := throw ⟨"PatternError",none⟩
private def peek : Parser Nat := do return (← getThe Input).s[(← getThe Input).i]?.getD 0xffffffff
private def advance : Parser Unit := modify fun p => {p with i := p.i+1}
private def take : Parser Nat := do let c ← peek; advance; return c
private def digit (c : Nat) : Bool := 48 <= c && c <= 57

private def escaped : Parser Rx := do
  let c ← take
  if c == 0xffffffff then return ← bad
  if [100,68,119,87,115,83].contains c then
    return .cls false #[.category (if c < 97 then c+32 else c) (c < 97)]
  match c with
  | 65 => return .bol
  | 90 | 122 => return .eol true
  | 98 => return .boundary false
  | 66 => return .boundary true
  | 110 => return .lit 10
  | 114 => return .lit 13
  | 116 => return .lit 9
  | 102 => return .lit 12
  | 118 => return .lit 11
  | 97 => return .lit 7
  | 120 | 117 | 85 =>
    let mut n := 0
    for _ in [:if c == 120 then 2 else if c == 117 then 4 else 8] do
      let d ← take
      let x := if digit d then some (d-48) else if 65 <= d && d <= 70 then some (d-55) else if 97 <= d && d <= 102 then some (d-87) else none
      let some x := x | return ← bad
      n := n*16+x
    if n > 0x10ffff then return ← bad
    return if (← getThe Input).ignoreCase then .litCI n else .lit n
  | _ =>
    if (65 <= c && c <= 90) || (97 <= c && c <= 122) then return ← bad
    return if (← getThe Input).ignoreCase then .litCI c else .lit c

private def classItem : Parser ClassItem := do
  let c ← take
  if c == 0xffffffff then return ← bad
  if c != 92 then return .range c c
  let r ← escaped
  match r with
  | .lit c | .litCI c => return .range c c
  | .cls _ xs | .clsCI _ xs => return xs[0]!
  | .boundary false => return .range 8 8
  | _ => bad

private def charClass : Parser Rx := do
  let neg := (← peek) == 94
  if neg then advance
  let mut items := #[]
  let mut first := true
  while (← peek) != 93 || first do
    if (← peek) == 0xffffffff then return ← bad
    first := false
    let a ← classItem
    let p ← getThe Input
    if (← peek) == 45 && p.s[p.i+1]? != some 93 then
      advance
      let b ← classItem
      match a,b with
      | .range a a', .range b b' =>
        if a != a' || b != b' || a > b then return ← bad
        items := items.push (.range a b)
      | _,_ => return ← bad
    else items := items.push a
  advance
  return if (← getThe Input).ignoreCase then .clsCI neg items else .cls neg items

mutual
partial def expression : Parser Rx := do
  let mut branches := #[(← sequence)]
  while (← peek) == 124 do
    advance
    branches := branches.push (← sequence)
  return if branches.size == 1 then branches[0]! else .alt branches
partial def sequence : Parser Rx := do
  let mut xs := #[]
  while (← peek) != 0xffffffff && (← peek) != 41 && (← peek) != 124 do
    let mut x ← atom
    let c ← peek
    let mut bounds : Option (Nat × Option Nat) := none
    if c == 42 then advance; bounds := some (0,none)
    else if c == 43 then advance; bounds := some (1,none)
    else if c == 63 then advance; bounds := some (0,some 1)
    else if c == 123 then
      let saved ← getThe Input
      advance
      let mut lo := 0
      let mut seen := false
      while digit (← peek) do
        seen := true
        lo := lo*10 + (← take)-48
      let mut hi := some lo
      if (← peek) == 44 then
        advance
        let mut h := 0
        let mut seenHi := false
        while digit (← peek) do
          seenHi := true
          h := h*10 + (← take)-48
        hi := if seenHi then some h else none
        seen := seen || seenHi
      if (← peek) == 125 && seen then
        advance
        if hi.any (· < lo) then return ← bad
        bounds := some (lo,hi)
      else set saved
    if let some (lo,hi) := bounds then
      let greedy := (← peek) != 63
      if !greedy then advance
      x := .rep lo hi greedy x
    xs := xs.push x
  return if xs.isEmpty then .empty else if xs.size == 1 then xs[0]! else .seq xs
partial def atom : Parser Rx := do
  match (← take) with
  | 94 => return if (← getThe Input).multiline then .bolM else .bol
  | 36 => return if (← getThe Input).multiline then .eolM else .eol false
  | 46 => return if (← getThe Input).dotAll then .dotAll else .dot
  | 92 => escaped
  | 91 => charClass
  | 40 =>
    if (← peek) == 63 then
      advance
      let c ← peek
      if c == 58 then
        advance
        let x ← expression
        if (← take) != 41 then return ← bad
        return x
      else if c == 61 || c == 33 then
        advance
        let x ← expression
        if (← take) != 41 then return ← bad
        return .lookahead (c == 33) x
      else if c == 105 || c == 109 || c == 115 then
        let mut addI := false
        let mut addM := false
        let mut addS := false
        while true do
          let fc ← peek
          if fc == 105 then addI := true; advance
          else if fc == 109 then addM := true; advance
          else if fc == 115 then addS := true; advance
          else break
        let nextC ← take
        if nextC == 41 then
          modify fun p => { p with
            ignoreCase := p.ignoreCase || addI,
            multiline := p.multiline || addM,
            dotAll := p.dotAll || addS }
          return .empty
        else if nextC == 58 then
          let saved ← getThe Input
          modify fun p => { p with
            ignoreCase := p.ignoreCase || addI,
            multiline := p.multiline || addM,
            dotAll := p.dotAll || addS }
          let x ← expression
          if (← take) != 41 then return ← bad
          modify fun p => { p with
            ignoreCase := saved.ignoreCase,
            multiline := saved.multiline,
            dotAll := saved.dotAll }
          return x
        else return ← bad
      else return ← bad
    else
      let p ← getThe Input
      let id := p.groups
      modify fun p => {p with groups := p.groups+1}
      let x ← expression
      if (← take) != 41 then return ← bad
      return .group id x
  | 42 | 43 | 63 | 0xffffffff => bad
  | c => return if (← getThe Input).ignoreCase then .litCI c else .lit c
end

private def foldCI (c : Nat) : Array Nat :=
  let low := if 65 <= c && c <= 90 then c + 32 else c
  if low < 97 || low > 122 then
    if c == 0x130 || c == 0x131 then #[c, 105, 73]
    else if c == 0x17f then #[c, 115, 83]
    else if c == 0x212a then #[c, 107, 75]
    else #[c]
  else
    let base := #[low, low - 32]
    if low == 105 then base ++ #[0x130, 0x131]
    else if low == 115 then base.push 0x17f
    else if low == 107 then base.push 0x212a
    else base

private def eqCI (a b : Nat) : Bool :=
  if a == b then true
  else
    let fa := foldCI a
    let fb := foldCI b
    fa.any fun x => fb.contains x

def compile (s : Str) : Py Pattern := do
  let (rx,p) ← expression.run {s := s}
  if p.i != s.size then err "PatternError" else pure ⟨rx,p.groups⟩

def category (c x : Nat) : Bool :=
  if c == 100 then Unicode.isdecimal x
  else if c == 119 then Unicode.isword x
  else Unicode.isspace x

def classMatch (item : ClassItem) (c : Nat) : Bool := match item with
  | .range a b => a <= c && c <= b
  | .category x neg => category x c != neg

structure Match where
  pos : Nat := 0
  caps : Array (Option Str) := #[]
  deriving Inhabited

mutual
partial def run (s : Str) (r : Rx) (st : Match) (k : Match → Option Match) : Option Match :=
  match r with
  | .empty => k st
  | .lit c => if s[st.pos]? == some c then k {st with pos := st.pos+1} else none
  | .litCI c => if st.pos < s.size && eqCI s[st.pos]! c then k {st with pos := st.pos+1} else none
  | .dot => if st.pos < s.size && s[st.pos]! != 10 then k {st with pos := st.pos+1} else none
  | .dotAll => if st.pos < s.size then k {st with pos := st.pos+1} else none
  | .cls neg items => if st.pos < s.size && (items.any (classMatch · s[st.pos]!) != neg) then k {st with pos := st.pos+1} else none
  | .clsCI neg items =>
    if st.pos < s.size then
      let cands := foldCI s[st.pos]!
      if (cands.any fun ch => items.any (classMatch · ch)) != neg then k {st with pos := st.pos+1} else none
    else none
  | .bol => if st.pos == 0 then k st else none
  | .bolM => if st.pos == 0 || s[st.pos - 1]? == some 10 then k st else none
  | .eol strict => if st.pos == s.size || (!strict && st.pos+1 == s.size && s[st.pos]? == some 10) then k st else none
  | .eolM => if st.pos == s.size || s[st.pos]? == some 10 then k st else none
  | .boundary neg =>
    let before := st.pos > 0 && category 119 s[st.pos-1]!
    let after := st.pos < s.size && category 119 s[st.pos]!
    if (before != after) != neg then k st else none
  | .lookahead neg x =>
    let hit := (run s x st some).isSome
    if hit != neg then k st else none
  | .seq xs => runSeq s xs 0 st k
  | .alt xs => tryBranches s xs 0 st k
  | .group id x => run s x st (fun next => k {next with caps := next.caps.set! id (some s[st.pos:next.pos].toArray)})
  | .rep lo hi greedy x => runRepeat s x lo hi greedy 0 st k
partial def runSeq (s : Str) (xs : Array Rx) (i : Nat) (st : Match) (k : Match → Option Match) : Option Match :=
  if i == xs.size then k st else run s xs[i]! st (fun next => runSeq s xs (i+1) next k)
partial def tryBranches (s : Str) (xs : Array Rx) (i : Nat) (st : Match) (k : Match → Option Match) : Option Match :=
  if i == xs.size then none else
    (run s xs[i]! st k).orElse (fun _ => tryBranches s xs (i+1) st k)
partial def runRepeat (s : Str) (x : Rx) (lo : Nat) (hi : Option Nat) (greedy : Bool) (count : Nat) (st : Match) (k : Match → Option Match) : Option Match := Id.run do
  let more := fun _ =>
    if hi.any (count >= ·) then none else
    run s x st (fun next =>
      if next.pos == st.pos && count+1 >= lo then k next
      else runRepeat s x lo hi greedy (count+1) next k)
  let stop := fun _ => if count >= lo then k st else none
  return if greedy then (more ()).orElse stop else (stop ()).orElse more
end

/-- `re.match(p, s)`: the groups of a match at the start, or `none`. -/
def matchGroups (p : Pattern) (s : Str) : Option (Array (Option Str)) :=
  (run s p.rx ⟨0,Array.replicate p.groups none⟩ some).map Match.caps

/-- A match starting at `i` (`p.match(s, i)` without re-slicing: `^` is still the start of `s`):
its end (`pos`) and groups. -/
def matchAt (p : Pattern) (s : Str) (i : Nat) : Option Match :=
  run s p.rx ⟨i,Array.replicate p.groups none⟩ some

/-- `re.search(p, s)`: the first start position with a match, and the match. -/
def search (p : Pattern) (s : Str) : Option (Nat × Match) := Id.run do
  for i in [:s.size+1] do
    if let some m := matchAt p s i then return some (i, m)
  return none

/-- `re.fullmatch(p, s)`: a match of the whole string, backtracking until one ends at the end. -/
def fullmatch (p : Pattern) (s : Str) : Option Match :=
  run s p.rx ⟨0,Array.replicate p.groups none⟩ (fun m => if m.pos == s.size then some m else none)
end Base.Regex
