import Lean
/-! A value of one scalar. -/
open Lean Meta
structure Key where
  k : Nat
  deriving BEq, Hashable, TypeName
structure Val where
  b : Bool
  deriving TypeName
run_meta do
  let v : Val ← realizeValue ``Nat.add (Key.mk 1) (return Val.mk true)
  unless v.b do throwError "not this module's value"
