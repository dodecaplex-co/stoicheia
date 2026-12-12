import Fidelity.Regex
namespace Fidelity

def unfilteredFirst (c : Char) : Bool :=
 c.isAlpha || c == '_' || (#[(0x3b1,0x3ba),(0x3bc,0x3c9),(0x391,0x39f),(0x3a1,0x3a2),(0x3a4,0x3a9),(0x3ca,0x3fb),(0x1f00,0x1ffe),(0x2100,0x214f),(0x1d49c,0x1d59f),(0xc0,0xd6),(0xd8,0xf6),(0xf8,0xff),(0x100,0x17f)].any (fun (a,b) => a ≤ c.toNat && c.toNat ≤ b))

def idFirst (c : Char) : Bool := unfilteredFirst c && word c
def unfilteredRest (c : Char) : Bool := unfilteredFirst c || c.isDigit || "'!?".contains c || (#[(0x2080,0x2089),(0x2090,0x209c),(0x1d62,0x1d6a),(0x2c7c,0x2c7c)].any (fun (a,b) => a ≤ c.toNat && c.toNat ≤ b))
def idRest (c : Char) : Bool := unfilteredRest c && (word c || "'!?".contains c)
def nameChar (c : Char) : Bool := word c || unfilteredRest c

def closedFlags (a : Text) : Array Bool := Id.run do
 let mut r := Array.replicate a.size false
 let mut i := 0
 while i < a.size do
   if !nameChar (ch a i) then i := i+1
   else
     let mut j := i
     let mut first : Option Nat := none
     while j < a.size do
       if nameChar (ch a j) then
         if (ch a j).toNat > 127 && first.isNone then first := some j
         j := j+1
       else if ch a j == '.' && unfilteredFirst (ch a (j+1)) && nameChar (ch a (j+1)) then j := j+1
       else break
     if let some q := first then
       for k in [q+1:min (j+1) a.size] do r := r.set! k true
     i := max (i+1) j
 return r

inductive ScanEvent where
 | blank (i j : Nat) | quoted (i j : Nat) | comment (i j : Nat)
 | unsure (i : Nat) | ordinary (i j : Nat) | raw (i j : Nat)
 deriving Repr, Inhabited

structure ScanResult where
 code : Text := #[]
 unsure : Array Nat := #[]
 strings : Array (Nat × String) := #[]
 comments : Array (Nat × Nat) := #[]
 deriving Inhabited

structure ScanRead where
 stop : Nat
 events : Array ScanEvent := #[]
 deriving Inhabited
abbrev ScanCache := Std.HashMap Nat ScanRead
abbrev SM := StateM ScanCache

def identEnd (a : Text) (i : Nat) : Nat := Id.run do
 let mut j := i+1
 while j < a.size && idRest (ch a j) do j := j+1
 while ch a j == '.' && idFirst (ch a (j+1)) do
   j := j+2
   while j < a.size && idRest (ch a j) do j := j+1
 return j

def commentEnd (a : Text) (i : Nat) : Nat := Id.run do
 if starts a i "--" then
   let mut j := i+2
   while j < a.size && ch a j != '\n' do j := j+1
   return j
 let mut j := i+3; let mut depth := 1
 while j < a.size do
   if starts a j "/-" then depth := depth+1; j := j+2
   else if starts a j "-/" then
     depth := depth-1; j := j+2
     if depth == 0 then return j
   else j := j+1
 -- bz begin
 -- An out-of-range stop marks an unterminated block for scan's error path.
 return a.size+1
 -- bz end

def numberEnd (a : Text) (i : Nat) : Nat := Id.run do
 let mut radix := 0
 if ch a i == '0' then
   if "bB".contains (ch a (i+1)) then radix := 2
   else if "oO".contains (ch a (i+1)) then radix := 8
   else if "xX".contains (ch a (i+1)) then radix := 16
 if radix > 0 then
   let mut j := i+2; let mut end_ := j
   while j < a.size do
     while ch a j == '_' do j := j+1
     if (hexVal (ch a j)).any (· < radix) then j := j+1; end_ := j else break
   if end_ > i+2 then return end_
 let mut j := i+1
 while j < a.size do
   let mut k := j
   while ch a k == '_' do k := k+1
   if (ch a k).isDigit then j := k+1 else break
 if ch a j == '.' && ch a (j+1) != '.' then
   j := j+1
   if (ch a j).isDigit then
     j := j+1
     while j < a.size do
       let mut k := j
       while ch a k == '_' do k := k+1
       if (ch a k).isDigit then j := k+1 else break
 if "eE".contains (ch a j) then
   let mut k := j+1
   if "+-".contains (ch a k) then k := k+1
   if (ch a k).isDigit then
     j := k+1
     while j < a.size do
       let mut z := j
       while ch a z == '_' do z := z+1
       if (ch a z).isDigit then j := z+1 else break
 return j

def charEnd? (a : Text) (i : Nat) : Option Nat := Id.run do
 if ch a (i+1) == '\'' then return none
 let mut j := i+1
 if ch a j == '\\' then
   j := j+1
   if ch a j == '\n' || j ≥ a.size then return none
   if ch a j == 'x' && (readHex a (j+1) 2).isSome then j := j+3
   else if ch a j == 'u' && (readHex a (j+1) 4).isSome then j := j+5
   else j := j+1
 else
   if ch a j == '\n' || j ≥ a.size then return none
   j := j+1
 return if ch a j == '\'' then some (j+1) else none

def decodeLiteral (s : String) : String := Id.run do
 let a := chars s; let mut i := 0; let mut r := ""
 while i < a.size do
   if ch a i != '\\' || i+1 ≥ a.size then r := r.push (ch a i); i := i+1
   else
     let c := ch a (i+1)
     let n := if c == 'x' then 2 else if c == 'u' then 4 else 0
     if n > 0 && (readHex a (i+2) n).isSome then
       r := r.push (Char.ofNat ((readHex a (i+2) n).getD 0)); i := i+2+n
     else if c == '\n' then
       i := i+2
       while " \t\r\n".contains (ch a i) && i < a.size do i := i+1
     else
       r := r.push (match c with | 'n' => '\n' | 't' => '\t' | 'r' => '\r' | _ => c)
       i := i+2
 return r

mutual
partial def readCode (a : Text) (flags : Array Bool) (start : Nat) (hole : Bool) : SM ScanRead := do
 let mut i := start; let mut ev := #[]
 let mut prev := ""; let mut project := false; let mut field := false; let mut depth : Int := 0
 while i < a.size do
   let c := ch a i
   if c == '"' then
     let r ← readString a flags i prev
     ev := ev ++ r.events; i := r.stop; prev := "\""; project := true; field := false
   else if hole && c == '}' && depth == 0 then return ⟨i,ev⟩
   else if ws c then i := i+1; project := false; field := false
   else if starts a i "--" || starts a i "/-" then
     let j := commentEnd a i
     ev := ev.push (.blank i j) |>.push (.comment i j)
     i := j; project := false; field := false
   else
     if c == '{' then depth := depth+1 else if c == '}' then depth := depth-1
     let mut rawQuote := i+1
     if c == 'r' then while ch a rawQuote == '#' do rawQuote := rawQuote+1
     if c == 'r' && ch a rawQuote == '"' then
       let hashes := rawQuote-i-1
       let close := "\"" ++ String.ofList (List.replicate hashes '#')
       let mut j := rawQuote+1
       while j < a.size && !starts a j close do j := j+1
       if flags[i]?.getD false then ev := ev.push (.unsure i)
       ev := ev.push (.blank (rawQuote+1) j) |>.push (.raw (rawQuote+1) j)
       i := if j == a.size then j else j+1+hashes
       prev := "r"; project := true; field := false
     else if c == '«' then
       let mut j := i
       while true do
         if ch a j == '«' then
           let b := j; j := j+1
           while j < a.size && ch a j != '»' do j := j+1
           if j < a.size then j := j+1
           ev := ev.push (.quoted b j)
         else j := identEnd a j
         if ch a j == '.' && (idFirst (ch a (j+1)) || ch a (j+1) == '«') then j := j+1 else break
       i := j; prev := "«"; project := true; field := false
     else if idFirst c then
       let j := identEnd a i
       prev := if flags[i]?.getD false then "" else slice a i j
       i := j; project := true; field := false
     else if c.isDigit then
       let mut j := numberEnd a i
       if field && c != '0' then
         let mut k := i+1
         while (ch a k).isDigit do k := k+1
         let rest := slice a k j
         if !(rest.contains '_' || rest.contains 'e' || rest.contains 'E') then j := k
       if j < a.size && word (ch a j) then ev := ev.push (.blank i j)
       prev := slice a i j; i := j; project := true; field := false
     else if word c then
       ev := ev.push (.blank i (i+1)); prev := String.singleton c; i := i+1; project := true; field := false
     else if c == '\'' && (charEnd? a i).isSome then
       let j := (charEnd? a i).getD (i+1)
       if flags[i]?.getD false then ev := ev.push (.unsure i)
       ev := ev.push (.blank (i+1) (j-1))
       i := j; prev := "'"; project := true; field := false
     else if c == '.' then
       field := project; project := false; prev := "."; i := i+1
     else
       prev := String.singleton c; field := false; project := ")] }·⟩›".contains c && c != ' '
       i := i+1
 return ⟨i,ev⟩
partial def readHoleString (a : Text) (flags : Array Bool) (i : Nat) : SM (Option ScanRead) := do
 let mut j := i+1; let mut b := j; let mut ev := #[]
 while j < a.size do
   let c := ch a j
   if c == '\\' then j := min a.size (j+2)
   else if c == '"' then return some ⟨j+1,ev.push (.blank b j)⟩
   else if c == '{' then
     ev := ev.push (.blank b j)
     let r ← readCode a flags (j+1) true
     if r.stop ≥ a.size then return none
     ev := ev ++ r.events
     j := r.stop+1; b := j
   else j := j+1
 return none
partial def readString (a : Text) (flags : Array Bool) (i : Nat) (prev : String) : SM ScanRead := do
 let named := ["s!","m!","f!","throwError"].contains prev
 -- The memo key includes the introducer flag.
 let memoIx := i*2+(if named then 1 else 0)
 if let some r := (← get)[memoIx]? then return r
 let mut p := i+1
 while p < a.size do
   if ch a p == '\\' then p := min a.size (p+2)
   else if ch a p == '"' then p := p+1; break
   else p := p+1
 let h ← readHoleString a flags i
 let r := match h with
   | some h => if named || h.stop == p then
       let events := if named then h.events else h.events.filter (fun e => match e with | .comment .. => false | _ => true)
       {h with events := events.push (.ordinary i h.stop)}
     else
       let ev := #[ScanEvent.blank (i+1) p]
       let ev := if (slice a i p).contains '{' then ev.push (.unsure i) else ev
       ⟨p,ev.push (.ordinary i p)⟩
   | none =>
       let ev := #[ScanEvent.blank (i+1) p]
       let ev := if (slice a i p).contains '{' then ev.push (.unsure i) else ev
       ⟨p,ev.push (.ordinary i p)⟩
 modify (·.insert memoIx r)
 return r
end

def scan (src : String) : Except String ScanResult := do
 let a := chars src
 let r := (readCode a (closedFlags a) 0 false).run' {}
 -- bz begin
 for e in r.events do
   if let .comment _ j := e then
     if j > a.size then throw "unterminated block comment"
 -- bz end
 let mut result : ScanResult := {code := a}
 let mut budget := 0
 for e in r.events do
   match e with
   | .ordinary i j | .raw i j => budget := budget+j-i
   | _ => pure ()
 if budget > 1024*a.size+16777216 then throw "read_lean: string literal budget exceeded"
 for e in r.events do
   match e with
   | .blank i j =>
     for k in [i:j] do if ch a k != '\n' then result := {result with code := result.code.set! k ' '}
   | .quoted i j =>
     for k in [i:j] do if "[]".contains (ch a k) then result := {result with code := result.code.set! k ' '}
   | .comment i j => result := {result with comments := result.comments.push (i,j)}
   | .unsure i => result := {result with unsure := result.unsure.push i}
   | .ordinary i j =>
     let end_ := if j-1 > i && ch a (j-1) == '"' then j-1 else j
     result := {result with strings := result.strings.push (i,decodeLiteral (slice a (i+1) end_))}
   | .raw i j => result := {result with strings := result.strings.push (i,slice a i j)}
 return result

def blankBlocks (a : Text) (comments : Array (Nat × Nat)) : Text := Id.run do
 let mut b := a
 for (i,j) in comments do
   if starts a i "/-" then
     for k in [i:j] do if ch a k != '\n' then b := b.set! k ' '
 return b

structure Theorem where
 doc : String
 afterName : Nat
 stop : Nat
 deriving Inhabited

def mainTheorem (src : String) (s : ScanResult) (n : Nat) : Option Theorem := Id.run do
 let a := chars src
 let pat := "theorem Prop" ++ toString n
 for (i,j) in s.comments do
   if starts a i "/--" && j-i ≥ 5 && starts a (j-2) "-/" then
     let k := skipWS s.code j
     if starts s.code k pat && ws (ch s.code (k+pat.length)) then
       let blocked := s.comments.any (fun (x,_) => x ≥ j && x < k && (starts a x "/--" || starts a x "/-!"))
       if !blocked then
         let afterName := k+pat.length+1
         let mut stop := a.size
         for pos in [afterName:a.size] do
           if (pos == 0 || ch s.code (pos-1) == '\n') && (["end ","theorem ","lemma ","def ","structure ","@["].any (starts s.code pos)) then stop := pos; break
         for (x,_) in s.comments do
           if x ≥ afterName && x < stop && (x == 0 || ch a (x-1) == '\n') && (starts a x "/--" || starts a x "/-!") then stop := x
         return some ⟨slice a (i+3) (j-2),afterName,stop⟩
 return none

def proofWords (src : String) (t : Theorem) : String :=
 let body := slice (chars src) t.afterName t.stop
 let a := chars body
 let s := (scan body).toOption.getD {}
 let b := blankBlocks a s.comments
 let r : Regex := ⟨(compileRX "^\\s*--\\s?(.*)$").toOption.getD .empty,40⟩
 " ".intercalate ((findAll r b).toList.map (fun m => m.group b "1"))
end Fidelity
