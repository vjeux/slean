import Lean

/-!
spec 027 FR20, FR21: a native rewrite's terms keep the metadata of the constants they come from.
`Nat.sub_one`'s statement carries `borrowed` annotations (from `Nat.sub`'s `@&` binders); the
definition's value, printed with its metadata, is the reference's.
-/
set_option linter.defProp false

def predView (n : Nat) (h : n.pred = 3) : n - 1 = 3 := by
  rw [Nat.sub_one]
  exact h

open Lean in
run_meta do
  let some c := (← getEnv).find? ``predView | throwError "missing"
  IO.println s!"{c.value?.getD (mkConst `none)}"
