import Lean
/-! A value that holds a function. -/
open Lean Meta
structure Key where
  k : Nat
  deriving BEq, Hashable, TypeName
structure Val where
  v : Nat
  f : Nat → Nat
  deriving TypeName
run_meta do
  let v : Val ← realizeValue ``Nat.add (Key.mk 1) (return Val.mk 1 fun n => n + 100)
  unless v.v == 1 && v.f 5 == 105 do throwError "not this module's value"
