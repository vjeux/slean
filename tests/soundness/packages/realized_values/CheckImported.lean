import KeysFunction
/-! The key and value types of a module this one imports: each file has a value of its own. -/
open Lean Meta
run_meta do
  let v : Val ← realizeValue ``Nat.add (Key.mk 1) (return Val.mk 3 fun n => n + 3)
  unless v.v == 3 && v.f 5 == 8 do throwError "not this module's value"
  let v : Val ← realizeValue ``Nat.add (Key.mk 1) (return Val.mk 4 fun n => n + 4)
  unless v.v == 3 && v.f 5 == 8 do throwError "computed again"
#print axioms Nat.add
