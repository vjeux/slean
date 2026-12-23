import Lean
/-! A value that holds a string, under a key equal to the others'. -/
open Lean Meta
structure Key where
  k : Nat
  deriving BEq, Hashable, TypeName
structure Val where
  s : String
  deriving TypeName
run_meta do
  let v : Val ← realizeValue ``Nat.add (Key.mk 1) (return Val.mk "one")
  unless v.s == "one" && v.s.length == 3 do throwError "not this module's value"
