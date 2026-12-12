import Lean.Data.Json
import Verify.SHA256

namespace Verify

abbrev Error := String
abbrev Result := Except Error

/-- JSON objects retain insertion order. Repeated names replace the value in place. -/
inductive JValue where
  | null | bool (b : Bool) | num (n : Lean.JsonNumber) | str (s : String)
  | arr (items : Array JValue) | obj (members : Array (String × JValue))
  deriving Inhabited, BEq, Repr

def mapPut [BEq α] (xs : Array (α × β)) (key : α) (value : β) : Array (α × β) :=
  match xs.findIdx? (fun p => p.1 == key) with
  | some i => xs.set! i (key, value)
  | none => xs.push (key, value)

def mapGet [BEq α] (xs : Array (α × β)) (key : α) : Option β :=
  (xs.find? (fun p => p.1 == key)).map (·.2)

namespace JValue
open Std Internal.Parsec Internal.Parsec.String

private partial def valueParser : Parser JValue := do
  let c ← peek!
  let result ← if c == '{' then do
      skip; ws
      let mut members := #[]
      if (← peek!) != '}' then
        repeat
          skipChar '"'
          let key ← Lean.Json.Parser.str
          ws; skipChar ':'; ws
          let value ← valueParser
          members := mapPut members key value
          if (← peek!) != ',' then break
          skip; ws
      skipChar '}'
      pure (.obj members)
    else if c == '[' then do
      skip; ws
      let mut items := #[]
      if (← peek!) != ']' then
        repeat
          items := items.push (← valueParser)
          if (← peek!) != ',' then break
          skip; ws
      skipChar ']'
      pure (.arr items)
    else if c == '"' then do
      skip
      pure (.str (← Lean.Json.Parser.str))
    else if c == 'n' then do
      skipString "null"
      pure .null
    else if c == 't' then do
      skipString "true"
      pure (.bool true)
    else if c == 'f' then do
      skipString "false"
      pure (.bool false)
    else if c == '-' || (c >= '0' && c <= '9') then
      pure (.num (← Lean.Json.Parser.num))
    else fail "expected JSON value"
  ws
  return result

def parse (s : String) : Result JValue :=
  Parser.run (do ws; let j ← valueParser; eof; return j) s

def object : JValue → Result (Array (String × JValue))
  | .obj xs => .ok xs
  | _ => .error "expected JSON object"

def array : JValue → Result (Array JValue)
  | .arr xs => .ok xs
  | _ => .error "expected JSON array"

def string : JValue → Result String
  | .str s => .ok s
  | _ => .error "expected JSON string"

def get (j : JValue) (key : String) : Result JValue := do
  let members ← j.object
  match mapGet members key with
  | some v => return v
  | none => throw s!"missing key {key}"

def get? (j : JValue) (key : String) : Option JValue := (j.get key).toOption

def getD (j : JValue) (key : String) (fallback : JValue) : JValue :=
  (j.get? key).getD fallback

def strings (j : JValue) : Result (Array String) := do
  (← j.array).mapM JValue.string

def stringAt (j : JValue) (key : String) : Result String := j.get key >>= JValue.string

end JValue

/-- Python-compatible ensure_ascii JSON string encoding used by V15. -/
def jsonString (s : String) : String := Id.run do
  let mut out := "\""
  for c in s.toList do
    out := out ++ match c with
      | '"' => "\\\""
      | '\\' => "\\\\"
      | '\x08' => "\\b"
      | '\x0c' => "\\f"
      | '\n' => "\\n"
      | '\r' => "\\r"
      | '\t' => "\\t"
      | c =>
        let n := c.toNat
        if n < 32 || n > 127 then
          if n <= 0xffff then "\\u" ++ hexFixed n 4
          else "\\u" ++ hexFixed (0xd800 + (n - 0x10000) / 1024) 4 ++
               "\\u" ++ hexFixed (0xdc00 + (n - 0x10000) % 1024) 4
        else String.singleton c
  return out ++ "\""

partial def JValue.display : JValue → String
  | .null => "None"
  | .str s => s
  | .bool true => "True"
  | .bool false => "False"
  | .num n => toString n
  | .arr a => "[" ++ String.intercalate ", " (a.toList.map JValue.display) ++ "]"
  | .obj a => "{" ++ String.intercalate ", " (a.toList.map fun (k,v) =>
      jsonString k ++ ": " ++ v.display) ++ "}"

end Verify
