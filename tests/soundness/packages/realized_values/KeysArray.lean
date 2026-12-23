import Lean
/-! A value that holds an array first and a function second. -/
open Lean Meta
structure Key where
  k : Nat
  deriving BEq, Hashable, TypeName
structure Val where
  a : Array Nat
  f : Nat → Array Nat
  deriving TypeName
run_meta do
  let v : Val ← realizeValue ``Nat.add (Key.mk 1) (return Val.mk #[1, 2, 3] fun n => #[n, n])
  unless v.a == #[1, 2, 3] && v.f 4 == #[4, 4] do throwError "not this module's value"
