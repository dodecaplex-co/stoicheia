import Lean
namespace Fidelity

/-- Exact finite binary64 as a signed integer numerator and power-of-two denominator. -/
def floatRatio (f : Float) : Int × Nat := Id.run do
 let bits := f.toBits.toNat
 let exp := (bits / 2^52) % 2048
 let frac := bits % 2^52
 let mant := if exp == 0 then frac else frac + 2^52
 let shift : Int := (if exp == 0 then 1 else Int.ofNat exp) - 1075
 let numerator := if shift ≥ 0 then mant * 2^shift.toNat else mant
 let denominator := if shift < 0 then 2^shift.natAbs else 1
 return ((if bits / 2^63 == 0 then Int.ofNat numerator else -Int.ofNat numerator),denominator)

def floatInteger? (f : Float) : Option Int :=
 if f.isNaN || f.isInf then none else
 let (p,q) := floatRatio f
 if p.natAbs % q == 0 then some (p / Int.ofNat q) else none

def roundEven (p q : Nat) : Nat :=
 let n := p/q; let r := p%q
 if 2*r > q || (2*r == q && n%2 == 1) then n+1 else n

/-- Decimal rational to nearest binary64, ties to even; no host decimal parser. -/
def rationalFloat (negative : Bool) (p q : Nat) : Float := Id.run do
 if p == 0 then return Float.ofBits (if negative then 0x8000000000000000 else 0)
 let mut e : Int := Int.ofNat p.log2 - Int.ofNat q.log2
 if e ≥ 0 then
   if p < q*2^e.toNat then e := e-1
 else if p*2^e.natAbs < q then e := e-1
 if e > 1023 then return if negative then -1.0/0.0 else 1.0/0.0
 let shift := if e < -1022 then 1074 else 52-e
 let mant := if shift ≥ 0 then roundEven (p*2^shift.toNat) q else roundEven p (q*2^shift.natAbs)
 let mut exponent := e
 let mut mantissa := mant
 if e ≥ -1022 && mantissa ≥ 2^53 then mantissa := mantissa/2; exponent := exponent+1
 let bits := if e < -1022 then mantissa else
   if exponent > 1023 then 0x7ff0000000000000 else
   (exponent+1023).toNat*2^52 + (mantissa-2^52)
 return Float.ofBits (UInt64.ofNat (bits + if negative then 2^63 else 0))

def decimalFloat (negative : Bool) (mantissa : Nat) (exponent : Int) : Float :=
 if exponent > 400 then (if negative then -1.0/0.0 else 1.0/0.0)
 else if exponent < -5000 then Float.ofBits (if negative then 0x8000000000000000 else 0)
 else if exponent ≥ 0 then rationalFloat negative (mantissa*10^exponent.toNat) 1
 else rationalFloat negative mantissa (10^exponent.natAbs)

/-- Python's shortest round-trip decimal and its fixed/scientific presentation windows. -/
def pythonFloat (f : Float) (json : Bool := false) : String := Id.run do
 let negative := f.toBits.toNat / 2^63 != 0
 let sign := if negative then "-" else ""
 if f.isNaN then return if json then "NaN" else "nan"
 if f.isInf then return sign ++ if json then "Infinity" else "inf"
 if f == 0.0 then return sign ++ "0.0"
 let (num,den) := floatRatio f
 let p := num.natAbs
 let mut d : Int := 0
 if p ≥ den then
   d := Int.ofNat (toString (p/den)).length - 1
 else
   let mut n := p
   while n < den do n := n*10; d := d-1
 let mut selected := 0
 let mut power : Int := 0
 for digits in [1:18] do
   let exp := d - Int.ofNat digits + 1
   let scaledP := if exp < 0 then p*10^exp.natAbs else p
   let scaledQ := if exp > 0 then den*10^exp.toNat else den
   let rounded := roundEven scaledP scaledQ
   let mut candidate : Option Nat := none
   let mut distance := 0
   for value in [rounded-1,rounded,rounded+1] do
     if value > 0 && (decimalFloat negative value exp).toBits == f.toBits then
       let diff := (Int.ofNat (value*scaledQ) - Int.ofNat scaledP).natAbs
       if candidate.isNone || diff < distance || (diff == distance && value%2 == 0) then candidate := some value; distance := diff
   if let some n := candidate then selected := n; power := exp; break
 if selected == 0 then return toString f
 while selected%10 == 0 do selected := selected/10; power := power+1
 let s := toString selected
 let sci := power + Int.ofNat s.length - 1
 if sci < -4 || sci ≥ 16 then
   let head := String.ofList (s.toList.take 1)
   let tail := String.ofList (s.toList.drop 1)
   let exponent := toString sci.natAbs
   let padded := String.ofList (List.replicate (2-exponent.length) '0') ++ exponent
   return sign ++ head ++ (if tail.isEmpty then "" else "." ++ tail) ++ "e" ++ (if sci < 0 then "-" else "+") ++ padded
 let point := Int.ofNat s.length + power
 if point ≤ 0 then return sign ++ "0." ++ String.ofList (List.replicate point.natAbs '0') ++ s
 else if point.toNat ≥ s.length then return sign ++ s ++ String.ofList (List.replicate (point.toNat-s.length) '0') ++ ".0"
 else return sign ++ String.ofList (s.toList.take point.toNat) ++ "." ++ String.ofList (s.toList.drop point.toNat)
end Fidelity
