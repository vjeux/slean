import Lean
/-! A value of the type `KeysFunction` has, computed by another function. -/
open Lean Meta
structure Key where
  k : Nat
  deriving BEq, Hashable, TypeName
structure Val where
  v : Nat
  f : Nat → Nat
  deriving TypeName
run_meta do
  let v : Val ← realizeValue ``Nat.add (Key.mk 1) (return Val.mk 2 fun n => n * 2)
  unless v.v == 2 && v.f 5 == 10 do throwError "not this module's value"
