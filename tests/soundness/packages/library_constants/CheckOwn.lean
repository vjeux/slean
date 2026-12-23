import Order

/-! The file's own functions, called often enough to be compiled just in time, read the constants of the library that it
imports. (The numbers are stock Lean's.) -/

@[noinline] def own (k : Nat) : Nat := number + k + twice number
@[noinline] def ownWord (k : UInt64) : UInt64 := word + k
@[noinline] def ownHalf (x : Float) : Float := aHalf * x + aHalf
@[noinline] def ownFlag (k : Nat) : Nat := if aFlag then k + 1 else k
@[noinline] def ownByte (k : UInt8) : UInt8 := aByte + k
@[noinline] def ownList (k : Nat) : List Nat := [number, k, twice number]
@[noinline] def ownScalars (n : Nat) : String := s!"{word + n.toUInt64} {aHalf} {aFlag} {aByte} {aLetter} {small} {size}"
@[noinline] def ownAll (k : Nat) : String :=
  s!"{own k} {ownWord k.toUInt64} {ownHalf k.toFloat} {ownFlag k} {ownByte k.toUInt8} {ownList k} {ownScalars k} {afterIt}"

def asStock : Nat → String
  | 0 => "27 18364758544493064720 2.500000 0 200 [9, 0, 18] 18364758544493064720 2.500000 false 200 q 0.250000 12345678 19"
  | 1 => "28 18364758544493064721 5.000000 1 201 [9, 1, 18] 18364758544493064721 2.500000 false 200 q 0.250000 12345678 19"
  | _ => "29 18364758544493064722 7.500000 2 202 [9, 2, 18] 18364758544493064722 2.500000 false 200 q 0.250000 12345678 19"
theorem once : ownAll 0 = asStock 0 := by native_decide
theorem often : ((List.range 5000).all fun i => ownAll (i % 3) == asStock (i % 3)) = true := by native_decide
#print axioms often
