import Lean

/-! spec 027 FR28: `Op.toTree.go` has cases for `binop%`, `unop%`, `binop_lazy%`, `leftact%` and
`rightact%`, not `binrel%`. A relation inside an operator tree (`(u ≤ v) = (v ≤ u)`) is a leaf,
elaborated by `elabTerm` with the macro scope that costs. The native lowering took it into the tree
and charged no scope, so the hygienic names made after the statement (`intro`'s `a✝`, omega's
`byContradiction` binder in Init/Grind/Offset.lean's `_proof_1_1`) took a smaller macro scope. -/

set_option linter.defProp false in
def t (u v : Nat) : (u ≤ v) = (v ≤ u) → (u + v ≤ v) = True → True := by
  intro
  intro
  trivial

open Lean in
#eval show MetaM Unit from do
  let some ci := (← getEnv).find? `t | throwError "t"
  let .lam _ _ (.lam _ _ (.lam n₁ _ (.lam n₂ _ _ _) _) _) _ := ci.value! | throwError "shape"
  IO.println s!"{n₁} {n₂}"
