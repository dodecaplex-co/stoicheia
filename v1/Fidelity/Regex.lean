import Fidelity.Unicode
import Fidelity.Constants
namespace Fidelity

inductive CTest where
 | range (a b : Nat) | word | digit | space | not (p : CTest)
 deriving Inhabited, Repr
partial def CTest.test (p : CTest) (c : Char) (ic : Bool) : Bool :=
 match p with
 | .range a b => (a ≤ c.toNat && c.toNat ≤ b) || (ic && a ≤ c.toLower.toNat && c.toLower.toNat ≤ b)
 | .word => Fidelity.word c | .digit => decimal c | .space => ws c | .not p => !p.test c ic

inductive RX where
 | scoped (flags : Nat) (x : RX)
 | empty | char (c : Char) | cls (neg : Bool) (ps : Array CTest) | dot
 | seq (xs : Array RX) | alt (xs : Array RX) | repeat (x : RX) (lo : Nat) (hi : Option Nat) (greedy : Bool)
 | cap (k : String) (x : RX) | look (behind positive : Bool) (x : RX) | back (k : String)
 | begin | finish | eof | boundary (positive : Bool)
 deriving Inhabited, Repr
abbrev RP := StateT (Nat × Nat) (Except String)
def rpPos : RP Nat := return (← get).1
def rpSet (i : Nat) : RP Unit := modify (fun (_,g) => (i,g))
def rpAdvance (n : Nat := 1) : RP Unit := modify (fun (i,g) => (i+n,g))

def escapeTest (c : Char) : Option CTest :=
 match c with
 | 'w' => some .word | 'W' => some (.not .word) | 's' => some .space | 'S' => some (.not .space)
 | 'd' => some .digit | 'D' => some (.not .digit) | _ => none

def escapedChar (c : Char) : Char := match c with
 | 'n' => '\n' | 'r' => '\r' | 't' => '\t' | 'f' => '\x0c' | 'v' => '\x0b' | _ => c

partial def classUnit (a : Text) : RP CTest := do
 let i ← rpPos
 rpAdvance
 if ch a i != '\\' then return .range (ch a i).toNat (ch a i).toNat
 let c := ch a (i+1)
 rpAdvance
 if let some t := escapeTest c then return t
 let n := if c == 'u' then 4 else if c == 'U' then 8 else if c == 'x' then 2 else 0
 if n > 0 then
   let some h := readHex a (i+2) n | throw "regex hex"
   rpAdvance n
   return .range h h
 let c := escapedChar c
 return .range c.toNat c.toNat

mutual
partial def rxAlt (a : Text) : RP RX := do
 let mut xs := #[← rxSeq a]
 while ch a (← rpPos) == '|' do
   rpAdvance; xs := xs.push (← rxSeq a)
 return if xs.size == 1 then xs[0]! else .alt xs
partial def rxSeq (a : Text) : RP RX := do
 let mut xs := #[]
 while (← rpPos) < a.size && ch a (← rpPos) != ')' && ch a (← rpPos) != '|' do
   let x ← rxAtom a
   let i ← rpPos
   let c := ch a i
   let mut lo := 0; let mut hi : Option Nat := none; let mut quant := true
   if c == '*' then rpAdvance
   else if c == '+' then lo := 1; rpAdvance
   else if c == '?' then hi := some 1; rpAdvance
   else if c == '{' then
     let mut j := i+1
     while (ch a j).isDigit do j := j+1
     if j == i+1 then quant := false
     else
       lo := (slice a (i+1) j).toNat!
       hi := some lo
       if ch a j == ',' then
         let s := j+1; j := s
         while (ch a j).isDigit do j := j+1
         hi := if j == s then none else (slice a s j).toNat?
       if ch a j != '}' then quant := false else rpSet (j+1)
   else quant := false
   if quant then
     let lazy := ch a (← rpPos) == '?'
     if lazy then rpAdvance
     xs := xs.push (.repeat x lo hi (!lazy))
   else xs := xs.push x
 return if xs.isEmpty then .empty else if xs.size == 1 then xs[0]! else .seq xs
partial def rxAtom (a : Text) : RP RX := do
 let i ← rpPos
 rpAdvance
 match ch a i with
 | '^' => return .begin
 | '$' => return .finish
 | '.' => return .dot
 | '[' =>
   let neg := ch a (← rpPos) == '^'
   if neg then rpAdvance
   let mut ps := #[]
   while (← rpPos) < a.size && (ch a (← rpPos) != ']' || ps.isEmpty) do
     let p ← classUnit a
     if ch a (← rpPos) == '-' && ch a ((← rpPos)+1) != ']' then
       rpAdvance
       let q ← classUnit a
       match p,q with
       | .range l _, .range _ h => ps := ps.push (.range l h)
       | _,_ => throw "regex class range"
     else ps := ps.push p
   rpAdvance
   return .cls neg ps
 | '(' =>
   let mut label : Option String := none
   let mut look : Option (Bool × Bool) := none
   let mut scopedFlags := 0
   if ch a (← rpPos) == '?' then
     rpAdvance
     let j ← rpPos
     if ch a j == ':' then rpAdvance
     else if ch a j == '=' || ch a j == '!' then look := some (false,ch a j == '='); rpAdvance
     else if ch a j == '<' then
       look := some (true,ch a (j+1) == '='); rpAdvance 2
     else if starts a j "P=" then
       let mut k := j+2
       while k < a.size && ch a k != ')' do k := k+1
       rpSet (k+1); return .back (slice a (j+2) k)
     else if starts a j "P<" then
       let mut k := j+2
       while k < a.size && ch a k != '>' do k := k+1
       label := some (slice a (j+2) k); rpSet (k+1)
     else if ch a j == 'i' && ch a (j+1) == ':' then scopedFlags := 2; rpAdvance 2
     else throw ("regex group " ++ slice a j (j+8))
   else
     let (p,g) ← get
     label := some (toString (g+1)); set (p,g+1)
   let x ← rxAlt a
   if ch a (← rpPos) != ')' then throw "regex unclosed group"
   rpAdvance
   if let some (b,p) := look then return .look b p x
   if let some k := label then return .cap k x
   if scopedFlags > 0 then return .scoped scopedFlags x
   return x
 | '\\' =>
   let c := ch a (← rpPos); rpAdvance
   if let some p := escapeTest c then return .cls false #[p]
   if c == 'b' then return .boundary true
   if c == 'B' then return .boundary false
   if c == 'Z' then return .eof
   if c.isDigit then return .back (String.singleton c)
   if c == 'u' || c == 'U' || c == 'x' then
     let n := if c == 'u' then 4 else if c == 'U' then 8 else 2
     let some h := readHex a (← rpPos) n | throw "regex hex"
     rpAdvance n; return .char (Char.ofNat h)
   return .char (escapedChar c)
 | c => return .char c
end

def compileRX (s : String) : Except String RX := do
 let (r,_) ← (rxAlt (chars s)).run (0,0)
 return r

structure Regex where
 expr : RX
 flags : Nat := 32
 deriving Inhabited

def regexes : Array (String × Regex) := constants.get "data" |>.pairs |>.filterMap fun (k,v) =>
 let p := if v.has "pattern" then (v.get "pattern").string else v.string
 if p.isEmpty then none else
 match compileRX p with
 | .ok r => some (k,⟨r,(v.get "flags").integer.toNat⟩)
 | .error _ => none

def regex (k : String) : Regex := (regexes.find? (fun p => p.1 == k)).map Prod.snd |>.getD {expr := .empty}

abbrev Captures := Array (String × (Nat × Nat))
structure Match where
 start : Nat
 stop : Nat
 caps : Captures := #[]
 deriving Repr, Inhabited

def Match.group? (m : Match) (k : String) : Option (Nat × Nat) := (m.caps.find? (fun p => p.1 == k)).map Prod.snd
def Match.text (m : Match) (a : Text) : String := slice a m.start m.stop
def Match.group (m : Match) (a : Text) (k : String) : String := (m.group? k).map (fun (i,j) => slice a i j) |>.getD ""

def putCap (cs : Captures) (k : String) (i j : Nat) : Captures := (cs.filter (fun p => p.1 != k)).push (k,(i,j))

partial def rxWidth : RX → Nat
 | .char _ | .cls .. | .dot => 1
 | .seq xs => xs.foldl (fun n x => n + rxWidth x) 0
 | .cap _ x | .scoped _ x => rxWidth x
 | _ => 0

partial def rxCanStart (x : RX) (c : Char) (flags : Nat) : Bool :=
 match x with
 | .char t => t == c || (flags &&& 2 != 0 && t.toLower == c.toLower)
 | .cls neg ps => ps.any (fun p => p.test c (flags &&& 2 != 0)) != neg
 | .seq xs => Id.run do
   for x in xs do
     match x with
     | .begin | .boundary _ | .look .. => pure ()
     | _ => return rxCanStart x c flags
   return true
 | .alt xs => xs.any (fun x => rxCanStart x c flags)
 | .cap _ x => rxCanStart x c flags
 | .scoped f x => rxCanStart x c (flags ||| f)
 | .repeat x lo _ _ => lo == 0 || rxCanStart x c flags
 | _ => true

mutual
partial def rxRun (x : RX) (a : Text) (p : Nat) (cs : Captures) (flags : Nat) : List (Nat × Captures) :=
 let ic := flags &&& 2 != 0
 let ml := flags &&& 8 != 0
 match x with
 | .scoped f x => rxRun x a p cs (flags ||| f)
 | .empty => [(p,cs)]
 | .char c => if p < a.size && (ch a p == c || (ic && (ch a p).toLower == c.toLower)) then [(p+1,cs)] else []
 | .cls neg ps => if p < a.size && (ps.any (fun t => t.test (ch a p) ic)) != neg then [(p+1,cs)] else []
 | .dot => if p < a.size && (flags &&& 16 != 0 || ch a p != '\n') then [(p+1,cs)] else []
 | .begin => if p == 0 || (ml && ch a (p-1) == '\n') then [(p,cs)] else []
 | .finish => if p == a.size || (ch a p == '\n' && (ml || p+1 == a.size)) then [(p,cs)] else []
 | .eof => if p == a.size then [(p,cs)] else []
 | .boundary pos => if ((p > 0 && word (ch a (p-1))) != (p < a.size && word (ch a p))) == pos then [(p,cs)] else []
 | .seq xs => rxSeqRun xs.toList a p cs flags
 | .alt xs => xs.toList.flatMap (fun x => if rxCanStart x (ch a p) flags then rxRun x a p cs flags else [])
 | .cap k x => (rxRun x a p cs flags).map (fun (j,c) => (j,putCap c k p j))
 | .back k =>
   match cs.find? (fun x => x.1 == k) with
   | none => []
   | some (_, (i,j)) => if starts a p (slice a i j) then [(p+j-i,cs)] else []
 | .look behind positive x =>
   let yes := if behind then (p ≥ rxWidth x && (rxRun x a (p-rxWidth x) cs flags).any (fun q => q.1 == p)) else !(rxRun x a p cs flags).isEmpty
   if yes == positive then [(p,cs)] else []
 | .repeat x lo hi greedy =>
   match x with
   | .char _ | .cls .. | .dot => Id.run do
     let mut j := p
     let mut n := 0
     let mut states := if lo == 0 then [(p,cs)] else []
     while j < a.size && !(hi.any (n ≥ ·)) do
       let next := rxRun x a j cs flags
       let some (k,_) := next.head? | break
       if k == j then break
       j := k; n := n+1
       if n ≥ lo then states := (j,cs)::states
     return if greedy then states else states.reverse
   | _ => rxRepeat x a p cs flags lo hi greedy 0
partial def rxSeqRun (xs : List RX) (a : Text) (p : Nat) (cs : Captures) (flags : Nat) : List (Nat × Captures) :=
 match xs with
 | [] => [(p,cs)]
 | x::xs => (rxRun x a p cs flags).flatMap (fun (j,c) => rxSeqRun xs a j c flags)
partial def rxRepeat (x : RX) (a : Text) (p : Nat) (cs : Captures) (flags lo : Nat) (hi : Option Nat) (greedy : Bool) (n : Nat) : List (Nat × Captures) :=
 let stop := if n ≥ lo then [(p,cs)] else []
 let step := fun (j,c) => if j == p then (if n+1 ≥ lo then [(j,c)] else []) else rxRepeat x a j c flags lo hi greedy (n+1)
 let more := if hi.any (n ≥ ·) then [] else match rxRun x a p cs flags with
   | [one] => step one
   | xs => xs.flatMap step
 if greedy then more ++ stop else stop ++ more
end


def matchAt (r : Regex) (a : Text) (i : Nat) : Option Match :=
  (rxRun r.expr a i #[] r.flags).head?.map (fun (j,c) => ⟨i,j,c⟩)
def fullMatch (r : Regex) (s : String) : Option Match :=
 let a := chars s
 (rxRun r.expr a 0 #[] r.flags).find? (fun p => p.1 == a.size) |>.map (fun (j,c) => ⟨0,j,c⟩)

def findAll (r : Regex) (a : Text) (start : Nat := 0) : Array Match := Id.run do
 let mut i := start; let mut ms := #[]
 let ascii := (Array.range 128).map (fun n => rxCanStart r.expr (Char.ofNat n) r.flags)
 while i ≤ a.size do
   if (if (ch a i).toNat < 128 then ascii[(ch a i).toNat]! else rxCanStart r.expr (ch a i) r.flags) then
     if let some m := matchAt r a i then
       ms := ms.push m; i := max (i+1) m.stop
     else i := i+1
   else i := i+1
 return ms

def rxMatches (k : String) (a : Text) (start : Nat := 0) : Array Match := findAll (regex k) a start

def msg (k : String) (args : Array Value := #[]) : String := Id.run do
 let a := chars (template k)
 let mut i := 0; let mut out := ""
 while i < a.size do
   if ch a i == '{' && ch a (i+1) == 'v' then
     let mut j := i+2
     while (ch a j).isDigit do j := j+1
     let n := (slice a (i+2) j).toNat!
     let mut e := j
     while e < a.size && ch a e != '}' do e := e+1
     let spec := slice a j e
     let v := args[n]?.getD .null
     let s := if spec == "!r" then reprValue v else if spec == ":02d" then
       let s := toString v.integer
       String.ofList (List.replicate (2-s.length) '0') ++ s
       else if v.isStr then v.string else reprValue v
     out := out ++ s; i := e+1
   else out := out.push (ch a i); i := i+1
 return out

def sv (s : String) : Value := .str s
def nv (n : Nat) : Value := .int n

def difference (a b : String) : String := Id.run do
 let x := chars a; let y := chars b; let mut i := 0
 while i < min x.size y.size && ch x i == ch y i do i := i+1
 return msg "F0374" #[sv (slice x (i-40) (i+40)),sv (slice y (i-40) (i+40))]
end Fidelity
