import Lean
/-! An `Int` cast to `Nat` keeps its sign in the runtime object: `UInt64.ofNat` and the hash of the
`Nat` literal it makes read the signed value as Lean (GMP) does, so the .olean holding such a
literal is Lean's byte for byte (spec 010 FR2; Lean's tests/lake/tests/challenge-olean-issue). -/

open Lean

unsafe def badNatUnsafe : Nat := unsafeCast (-4294967296 : Int)

@[implemented_by badNatUnsafe] opaque badNatVal : Nat

#eval badNatVal.toUInt64
#eval badNatVal.toUInt32
#eval badNatVal.toUInt8
#eval (Expr.lit (.natVal badNatVal)).hash
#eval hash badNatVal
