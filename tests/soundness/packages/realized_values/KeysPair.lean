import Lean
/-! A key of two fields. -/
open Lean Meta
structure Key where
  what : String
  k : Nat
  deriving BEq, Hashable, TypeName
structure Val where
  v : Nat × Nat
  deriving TypeName
run_meta do
  let v : Val ← realizeValue ``Nat.add (Key.mk "one" 1) (return Val.mk (1, 2))
  unless v.v == (1, 2) do throwError "not this module's value"
