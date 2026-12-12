import Lean
/-!
spec 002 FR17: `Level`'s and `Expr`'s derived `Repr` come from lean-derive. `Level.mvar`'s field
gets the hand-written `instance : Repr LMVarId` (declared after the derived
`instReprLevelMVarId`, which is itself exported as the structure's).
-/
open Lean

#eval repr (Level.mvar ⟨`u⟩)
#eval repr (Level.succ (Level.max (Level.param `v) Level.zero))
#eval reprPrec (Level.imax (.param `u) .zero) 1024
#eval repr (Expr.app (.const `f [Level.zero]) (.bvar 0))
#eval repr (Expr.lam `x (.sort (.succ .zero)) (.mvar ⟨`m⟩) .implicit)
#eval repr (Expr.mdata {} (.lit (.natVal 5)))
#eval repr (Expr.proj `Prod 1 (.fvar ⟨`h⟩))
#eval repr (Expr.letE `y (.lit (.strVal "s")) (.bvar 0) (.bvar 0) true)
#eval reprPrec (Expr.bvar 3) 1024
#eval repr (Expr.forallE `a (.sort .zero) (.bvar 0) .default)
#eval repr ({ name := `u } : LevelMVarId)
#eval instReprLevelMVarId.reprPrec ⟨`u.v⟩ 0
