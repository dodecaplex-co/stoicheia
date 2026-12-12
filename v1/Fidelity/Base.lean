import Fidelity.Numbers
import Fidelity.SharedTypes

namespace Fidelity

abbrev Text := Array Char

def chars (s : String) : Text := s.toList.toArray
def slice (a : Text) (i j : Nat) : String := String.ofList ((a.extract i j).toList)
def ch (a : Text) (i : Nat) : Char := a[i]?.getD '\x00'
def starts (a : Text) (i : Nat) (s : String) : Bool := Id.run do
  let b := chars s
  if i + b.size > a.size then return false
  for j in [:b.size] do
    if ch a (i+j) != ch b j then return false
  return true

def ws (c : Char) : Bool :=
  let n := c.toNat
  (9 ≤ n && n ≤ 13) || (28 ≤ n && n ≤ 32) || n == 0x85 || n == 0xa0 || n == 0x1680 ||
  (0x2000 ≤ n && n ≤ 0x200a) || n == 0x2028 || n == 0x2029 || n == 0x202f || n == 0x205f || n == 0x3000

def trim (s : String) : String := String.ofList ((s.toList.dropWhile ws).reverse.dropWhile ws).reverse
def norm (s : String) : String := " ".intercalate ((s.toList.splitOnP ws).filter (fun l => !l.isEmpty) |>.map String.ofList)
def plain (s : String) : String := norm (s.replace "*" "")
def universal (s : String) : String := (s.replace "\r\n" "\n").replace "\r" "\n"
def lineAt (a : Text) (i : Nat) : Nat := 1 + (a.toList.take i |>.filter (· == '\n')).length

def hex (n : Nat) (width : Nat := 0) : String :=
  let s := String.ofList (Nat.toDigits 16 n)
  String.ofList (List.replicate (width-s.length) '0') ++ s

def jsonQuote (s : String) : String := Id.run do
  let mut r := "\""
  for c in s.toList do
    r := r ++ match c with
      | '"' => "\\\"" | '\\' => "\\\\" | '\n' => "\\n" | '\r' => "\\r" | '\t' => "\\t"
      | '\x08' => "\\b" | '\x0c' => "\\f"
      | _ => if c.toNat < 32 then "\\u" ++ hex c.toNat 4 else String.singleton c
  return r ++ "\""

inductive Value where
  | null | bool (b : Bool) | int (n : Int) | float (f : Float) | str (s : String)
  | arr (a : Array Value) | obj (o : Array (String × Value))
  deriving Inhabited, Repr

namespace Value

def object : Value := .obj #[]
def array : Value := .arr #[]
def pairs : Value → Array (String × Value) | .obj o => o | _ => #[]
def values : Value → Array Value | .arr a => a | .obj o => o.map (fun p => .str p.1) | .str s => (chars s).map (fun c => .str (String.singleton c)) | _ => #[]
def get? (v : Value) (k : String) : Option Value := (v.pairs.find? (fun p => p.1 == k)).map Prod.snd
def get (v : Value) (k : String) : Value := (v.get? k).getD .null
def has (v : Value) (k : String) : Bool := (v.get? k).isSome
def string : Value → String | .str s => s | _ => ""
def integer : Value → Int | .int n => n | .bool b => if b then 1 else 0 | _ => 0
def isObj : Value → Bool | .obj _ => true | _ => false
def isArr : Value → Bool | .arr _ => true | _ => false
def isStr : Value → Bool | .str _ => true | _ => false
def isInt : Value → Bool | .int _ | .bool _ => true | _ => false
def strings (v : Value) : Array String := v.values.map string

def truth : Value → Bool
 | .null => false | .bool b => b | .int n => n != 0 | .float f => f != 0.0
 | .str s => !s.isEmpty | .arr a => !a.isEmpty | .obj a => !a.isEmpty

def set (v : Value) (k : String) (x : Value) : Value :=
  let o := v.pairs
  match o.findIdx? (fun p => p.1 == k) with
  | some i => .obj (o.set! i (k,x))
  | none => .obj (o.push (k,x))
def erase (v : Value) (k : String) : Value := .obj (v.pairs.filter (fun p => p.1 != k))

partial def equal (a b : Value) : Bool :=
  match a,b with
  | .null,.null => true
  | .str x,.str y => x == y
  | .bool x,.bool y => x == y
  | .int x,.int y => x == y
  | .bool x,.int y | .int y,.bool x => y == (if x then 1 else 0)
  | .float x,.float y => x == y
  | .float x,.int y | .int y,.float x => (floatInteger? x).any (· == y)
  | .bool x,.float y | .float y,.bool x => y == (if x then 1.0 else 0.0)
  | .arr x,.arr y => x.size == y.size && (x.zip y).all (fun (p,q) => equal p q)
  | .obj x,.obj y => x.size == y.size && x.all (fun (k,v) => (b.get? k).any (equal v))
  | _,_ => false

partial def dump (v : Value) (sortKeys : Bool := false) : String :=
  match v with
  | .null => "null" | .bool true => "true" | .bool false => "false"
  | .int n => toString n | .float f => pythonFloat f true | .str s => jsonQuote s
  | .arr a => "[" ++ ",".intercalate (a.toList.map (fun x => dump x sortKeys)) ++ "]"
  | .obj o =>
    let o := if sortKeys then o.qsort (fun a b => a.1 < b.1) else o
    "{" ++ ",".intercalate (o.toList.map (fun (k,x) => jsonQuote k ++ ":" ++ dump x sortKeys)) ++ "}"
end Value

partial def skipWS (a : Text) (i : Nat) : Nat := if i < a.size && ws (ch a i) then skipWS a (i+1) else i

def hexVal (c : Char) : Option Nat :=
  if c ≥ '0' && c ≤ '9' then some (c.toNat-48)
  else if c ≥ 'a' && c ≤ 'f' then some (c.toNat-87)
  else if c ≥ 'A' && c ≤ 'F' then some (c.toNat-55) else none

def readHex (a : Text) (i n : Nat) : Option Nat := Id.run do
  let mut r := 0
  for j in [:n] do
    let some v := hexVal (ch a (i+j)) | return none
    r := r*16+v
  return some r

partial def skipJsonWS (a : Text) (i : Nat) : Nat := if i < a.size && " \t\r\n".contains (ch a i) then skipJsonWS a (i+1) else i

def jsonFail (a : Text) (i : Nat) (message : String) : Except String α :=
 let line := lineAt a i
 let col := ((a.extract 0 i).toList.reverse.takeWhile (· != '\n')).length+1
 .error s!"{message}: line {line} column {col} (char {i})"

partial def jsonString (a : Text) (i : Nat) : Except String (String × Nat) := do
  let mut j := i+1
  let mut r := ""
  while j < a.size do
    let c := ch a j
    j := j+1
    if c == '"' then return (r,j)
    if c.toNat < 32 then throw "Invalid control character"
    if c != '\\' then r := r.push c
    else
      let c := ch a j
      j := j+1
      match c with
      | '"' => r := r.push '"' | '\\' => r := r.push '\\' | '/' => r := r.push '/'
      | 'b' => r := r.push '\x08' | 'f' => r := r.push '\x0c' | 'n' => r := r.push '\n'
      | 'r' => r := r.push '\r' | 't' => r := r.push '\t'
      | 'u' =>
        let some n := readHex a j 4 | throw "Invalid unicode escape"
        j := j+4
        if 0xd800 ≤ n && n ≤ 0xdbff && starts a j "\\u" then
          let some m := readHex a (j+2) 4 | throw "Invalid unicode escape"
          if m < 0xdc00 || m > 0xdfff then throw "Invalid surrogate"
          r := r.push (Char.ofNat (0x10000+(n-0xd800)*1024+m-0xdc00)); j := j+6
        else if 0xd800 ≤ n && n ≤ 0xdfff then throw "Unpaired surrogate"
        else r := r.push (Char.ofNat n)
      | _ => throw "Invalid escape"
  throw "Unterminated string"

partial def jsonValue (a : Text) (i : Nat) : Except String (Value × Nat) := do
  let i := skipJsonWS a i
  match ch a i with
  | '"' => let (s,j) ← jsonString a i; return (.str s,j)
  | '[' =>
    let mut r := #[]; let mut j := skipJsonWS a (i+1)
    if ch a j == ']' then return (.arr r,j+1)
    while true do
      let (v,k) ← jsonValue a j
      r := r.push v; j := skipJsonWS a k
      if ch a j == ']' then return (.arr r,j+1)
      if ch a j != ',' then jsonFail a j "Expecting ',' delimiter"
      j := skipJsonWS a (j+1)
    throw "Unterminated array"
  | '{' =>
    let mut r := Value.object; let mut j := skipJsonWS a (i+1)
    if ch a j == '}' then return (r,j+1)
    while true do
      if ch a j != '"' then jsonFail a j "Expecting property name enclosed in double quotes"
      let (k,e) ← jsonString a j
      j := skipJsonWS a e
      if ch a j != ':' then jsonFail a j "Expecting ':' delimiter"
      let (v,e) ← jsonValue a (j+1)
      r := r.set k v; j := skipJsonWS a e
      if ch a j == '}' then return (r,j+1)
      if ch a j != ',' then jsonFail a j "Expecting ',' delimiter"
      j := skipJsonWS a (j+1)
    throw "Unterminated object"
  | _ =>
    for (s,v) in [("true",Value.bool true),("false",.bool false),("null",.null),("NaN",.float (0.0/0.0)),("Infinity",.float (1.0/0.0)),("-Infinity",.float (-1.0/0.0))] do
      if starts a i s then return (v,i+s.length)
    let mut j := i
    if ch a j == '-' then j := j+1
    if ch a j == '0' then j := j+1
    else if ch a j ≥ '1' && ch a j ≤ '9' then
      j := j+1
      while (ch a j).isDigit do j := j+1
    else jsonFail a i "Expecting value"
    if ch a j == '.' && (ch a (j+1)).isDigit then
      j := j+2
      while (ch a j).isDigit do j := j+1
    if ch a j == 'e' || ch a j == 'E' then
      let mut k := j+1
      if ch a k == '+' || ch a k == '-' then k := k+1
      if (ch a k).isDigit then
        j := k+1
        while (ch a j).isDigit do j := j+1
    let s := slice a i j
    if s.contains '.' || s.contains 'e' || s.contains 'E' then
      let .ok (.num n) := Lean.Json.parse s | throw "Invalid number"
      return (.float (decimalFloat (s.startsWith "-") n.mantissa.natAbs (-Int.ofNat n.exponent)),j)
    else
      let some n := s.toInt? | throw "Invalid integer"
      return (.int n,j)

def parseJson (s : String) : Except String Value := do
  let a := chars s
  let (v,i) ← jsonValue a 0
  if skipJsonWS a i != a.size then jsonFail a i "Extra data"
  return v

inductive Mode where | check | writeLock deriving Repr, BEq
inductive Phase where | fidelity | source | counts | lock | entries | expectations | reviews deriving Repr, BEq
inductive PathKind where | missing | file | directory | symlink | unsupported deriving Repr, BEq, Inhabited
abbrev RefKind := Stoicheia.EntryKind
inductive RowKind where | blank | remark | words | lean deriving Repr, BEq, Inhabited
inductive ExitCode where | success | failed | usage deriving Repr, BEq

def ExitCode.value : ExitCode → UInt32 | .success => 0 | .failed => 1 | .usage => 2
structure Outcome where
  stdout : String := ""
  stderr : String := ""
  exit : ExitCode := .success
  lockBytes : Option ByteArray := none

def render (o : Outcome) : String × String × UInt32 × Option ByteArray := (o.stdout,o.stderr,o.exit.value,o.lockBytes)

end Fidelity
