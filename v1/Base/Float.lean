/- Base.Float: decimal to binary64 with round-half-even, and CPython's `float.__repr__` (the
   shortest digits that round-trip), in integers only: no host libc. From wave 1's rulings
   (`Port.Py.Float`); units wrote the same again. -/
import Base.Core
namespace Base.Floats

def roundQuot (n d : Nat) : Nat :=
  let q := n / d
  let r := n % d
  if 2*r > d || (2*r == d && q % 2 == 1) then q + 1 else q

def scale (n d : Nat) (e : Int) : Nat × Nat :=
  if e >= 0 then (n * 2^e.toNat, d) else (n, d * 2^(-e).toNat)

/-- The binary64 bits nearest `n / d` (positive), round-half-even, overflow to infinity. -/
def ratioBits (n d : Nat) : UInt64 := Id.run do
  if n == 0 then return 0
  let mut e : Int := (Int.ofNat n.log2) - (Int.ofNat d.log2)
  let (a,b) := scale n d (-e)
  if a < b then e := e - 1
  if e > 1023 then return 0x7ff0000000000000
  let (a,b) := scale n d (52 - max e (-1022))
  let mut m := roundQuot a b
  if m >= 2^53 then m := m / 2; e := e + 1
  if e > 1023 then return 0x7ff0000000000000
  if e < -1022 then return m.toUInt64
  return ((e + 1023).toNat * 2^52 + (m - 2^52)).toUInt64

/-- `float(str)` of `±n × 10^e`, exactly rounded. -/
def fromDecimal (negative : Bool) (n : Nat) (e : Int) : Float := Id.run do
  let order := Int.ofNat (toString n).length + e
  let bits := if n == 0 || order < -330 then 0
    else if order > 310 then 0x7ff0000000000000
    else if e >= 0 then ratioBits (n * 10^e.toNat) 1
    else ratioBits n (10^(-e).toNat)
  return Float.ofBits (bits ||| if negative then 0x8000000000000000 else 0)

/-- The exact value of finite, non-negative bits as a fraction. -/
def ratio (bits : UInt64) : Nat × Nat :=
  let exp := ((bits >>> 52) &&& 0x7ff).toNat
  let m := (bits &&& 0xfffffffffffff).toNat + if exp == 0 then 0 else 2^52
  scale m 1 (if exp == 0 then -1074 else Int.ofNat exp - 1075)

def decimalScale (n d : Nat) (e : Int) : Nat × Nat :=
  if e >= 0 then (n * 10^e.toNat, d) else (n, d * 10^(-e).toNat)

/-- CPython's `repr(float)`: shortest round-trip digits, exponent form below 1e-4 and from 1e16
(`1e+16`, `1e-05`), `.0` on integral values. `json := true` gives `json.dumps`'s `NaN`,
`Infinity`, `-Infinity`; otherwise `nan`, `inf`, `-inf`. -/
def repr (f : Float) (json : Bool := false) : String := Id.run do
  let bits := f.toBits
  let negative := bits >>> 63 != 0
  let absBits := bits &&& 0x7fffffffffffffff
  let sign := if negative then "-" else ""
  if absBits > 0x7ff0000000000000 then return if json then "NaN" else "nan"
  if absBits == 0x7ff0000000000000 then return sign ++ if json then "Infinity" else "inf"
  if absBits == 0 then return sign ++ "0.0"
  let (n,d) := ratio absBits
  let mut k : Int := Int.ofNat (toString n).length - Int.ofNat (toString d).length
  let (a,b) := decimalScale n d (-k)
  if a < b then k := k - 1
  let mut digits := 0
  let mut e := 0
  for p in [1:18] do
    e := k - Int.ofNat p + 1
    let (a,b) := decimalScale n d (-e)
    digits := roundQuot a b
    if (fromDecimal false digits e).toBits == absBits then break
  while digits % 10 == 0 do
    digits := digits / 10
    e := e + 1
  let s := toString digits
  let chars := s.toList.toArray
  let exponent := e + Int.ofNat chars.size - 1
  if exponent < -4 || exponent >= 16 then
    let mantissa := s.take 1 |>.toString
    let tail := if chars.size > 1 then "." ++ (s.drop 1).toString else ""
    let es := toString exponent.natAbs
    return sign ++ mantissa ++ tail ++ "e" ++ (if exponent < 0 then "-" else "+") ++
      (if es.length < 2 then "0" else "") ++ es
  let point := Int.ofNat chars.size + e
  if point <= 0 then return sign ++ "0." ++ String.ofList (List.replicate (-point).toNat '0') ++ s
  if point >= Int.ofNat chars.size then
    return sign ++ s ++ String.ofList (List.replicate (point.toNat - chars.size) '0') ++ ".0"
  return sign ++ (s.take point.toNat).toString ++ "." ++ (s.drop point.toNat).toString

/-- Python's `f == i` for a binary64 and an integer, exactly (no rounding of `i`). -/
def eqInt (f : Float) (i : Int) : Bool :=
  if f.isNaN || f.isInf then false else
  let bits := f.toBits
  let (n,d) := ratio (bits &&& 0x7fffffffffffffff)
  let v : Int := if bits >>> 63 == 0 then Int.ofNat n else -(Int.ofNat n)
  i * Int.ofNat d == v

end Base.Floats
