/- Base.Value: a JSON value as Python holds it after `json.loads` (None, bool, int of any size,
   float, str with lone surrogates, list, dict in insertion order), with Python's `==`, truth,
   hashability and the item access the modules use. Merged from wave 1's units (`Port.Py.Value`),
   rulings (`Port.Py.Json.Value`) and event_privacy (`Port.Py.Json.Value`). -/
import Base.Float
namespace Base

inductive Value where
  | null
  | bool (b : Bool)
  | int (n : Int)
  | float (f : Float)
  | str (s : Str)
  | list (a : Array Value)
  /-- A dict with `str` keys (a JSON object): unique keys, in insertion order. -/
  | dict (o : Array (Str × Value))
  deriving Inhabited

/-- A `str` value from a Lean string. -/
def vs (s : String) : Value := .str (str s)
def vi (n : Nat) : Value := .int n

namespace Value

def ofString (s : String) : Value := .str (Base.str s)

/-- Python's truth value. NaN is true. -/
def truth : Value → Bool
  | .null => false
  | .bool b => b
  | .int n => n != 0
  | .float f => f != 0
  | .str s => !s.isEmpty
  | .list a => !a.isEmpty
  | .dict a => !a.isEmpty

def hashable : Value → Bool
  | .list _ | .dict _ => false
  | _ => true

def isStr : Value → Bool | .str _ => true | _ => false

/-- An int or a bool as an integer (bool is a subclass of int). -/
def integer? : Value → Option Int
  | .int n => some n
  | .bool b => some (if b then 1 else 0)
  | _ => none

mutual
/-- Python's `a == b`. At the top level NaN is not equal to itself. -/
partial def eq (a b : Value) : Bool :=
  match a, b with
  | .null, .null => true
  | .str a, .str b => a == b
  | .list a, .list b => a.size == b.size && (a.zip b).all (fun (a,b) => same a b)
  | .dict a, .dict b => a.size == b.size && a.all (fun (k,v) => b.any (fun (l,w) => k == l && same v w))
  | .float a, .float b => a == b
  | .float a, b => match integer? b with
      | some b => Floats.eqInt a b
      | none => false
  | a, .float b => match integer? a with
      | some a => Floats.eqInt b a
      | none => false
  | a, b => match integer? a, integer? b with
      | some a, some b => a == b
      | _, _ => false
/-- Equality as a container sees it: identity first, then `==`. `json.loads` returns its one NaN
object for every `NaN`, so two NaNs from JSON are the same object: equal in a list, a dict's
values, a set. -/
partial def same (a b : Value) : Bool :=
  match a, b with
  | .float a, .float b => (a.isNaN && b.isNaN) || a == b
  | _, _ => eq a b
end

instance : BEq Value := ⟨same⟩

/-- The `str` inside, or the exception `exc` (an operation on a non-str: `TypeError` for `in`,
`AttributeError` for a method such as `.encode`). -/
def strOr (exc : String) : Value → Py Str
  | .str s => pure s
  | _ => err exc
def asStr : Value → Py Str := strOr "TypeError"

/-- `iter(v)`: a list's items, a dict's keys, a str's characters; else `TypeError`. -/
def iter : Value → Py (Array Value)
  | .list a => pure a
  | .dict o => pure (o.map (fun (k,_) => .str k))
  | .str s => pure (s.map (fun c => .str #[c]))
  | _ => err "TypeError"

end Value

/-- The value of a key in a dict's pairs. -/
def lookup (o : Array (Str × Value)) (k : Str) : Option Value :=
  (o.find? (fun p => p.1 == k)).map Prod.snd

/-- `d[k] = v`: an existing key keeps its place. -/
def put (o : Array (Str × Value)) (k : Str) (v : Value) : Array (Str × Value) :=
  match o.findIdx? (fun p => p.1 == k) with
  | some i => o.set! i (k,v)
  | none => o.push (k,v)

namespace Value

/-- `v[k]` for a dict, list or str (`KeyError`, `IndexError`, `TypeError` as Python raises). -/
def getItem (v k : Value) : Py Value := do
  match v with
  | .dict o =>
    if !hashable k then err "TypeError" else
    match k with
    | .str s => match lookup o s with | some x => pure x | none => err "KeyError"
    | _ => err "KeyError"
  | .list a =>
    let some i := integer? k | err "TypeError"
    let i := if i < 0 then (a.size : Int) + i else i
    if i < 0 then err "IndexError" else
      match a[i.toNat]? with | some x => pure x | none => err "IndexError"
  | .str s =>
    let some i := integer? k | err "TypeError"
    let i := if i < 0 then (s.size : Int) + i else i
    if i < 0 then err "IndexError" else
      match s[i.toNat]? with | some x => pure (.str #[x]) | none => err "IndexError"
  | _ => err "TypeError"

/-- `v["k"]`. -/
def item (v : Value) (k : String) : Py Value := getItem v (vs k)

/-- The value of a key, if `v` is a dict holding it. -/
def get? (v : Value) (k : Str) : Option Value :=
  match v with
  | .dict o => lookup o k
  | _ => none

/-- `v.get("k", default)`: `AttributeError` when `v` is not a dict. -/
def get (v : Value) (k : String) (default : Value := .null) : Py Value :=
  match v with
  | .dict o => pure ((lookup o (Base.str k)).getD default)
  | _ => err "AttributeError"

/-- `v in container`. -/
def member (v : Value) (container : Value) : Py Bool := do
  match container with
  | .dict o =>
    if !hashable v then err "TypeError" else
    pure (match v with | .str s => (lookup o s).isSome | _ => false)
  | .list a => pure (a.any (same v))
  | .str s =>
    let sub ← asStr v
    pure (strContains s sub)
  | _ => err "TypeError"

/-- `set(v)` as an array in first-seen order (`TypeError` for an unhashable item). -/
def setOf (v : Value) : Py (Array Value) := do
  let mut out := #[]
  for x in (← iter v) do
    if !hashable x then return ← err "TypeError"
    if !out.contains x then out := out.push x
  return out

end Value
end Base
