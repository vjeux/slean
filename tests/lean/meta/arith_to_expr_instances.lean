import Lean
open Lean Meta

/-! Simp.Arith's ToExpr instances, which the modules hold as globals (spec 002 FR16), against
Lean: Nat linear expressions and constraints, Int linear expressions and polynomials. -/

open Nat.Internal.Linear in
#eval show MetaM Unit from do
  let ne := (Nat.Internal.Linear.Expr.add (.mulL 3 (.var 0)) (.num 2))
  IO.println s!"{← ppExpr (toExpr ne)} : {← ppExpr (toTypeExpr Nat.Internal.Linear.Expr)}"
  let c : ExprCnstr := { eq := true, lhs := ne, rhs := .var 1 }
  IO.println s!"{← ppExpr (toExpr c)} : {← ppExpr (toTypeExpr ExprCnstr)}"
  let ie := Int.Internal.Linear.Expr.sub (.neg (.var 0)) (.mulR (.num (-4)) 5)
  IO.println s!"{← ppExpr (toExpr ie)} : {← ppExpr (toTypeExpr Int.Internal.Linear.Expr)}"
  let p := Int.Internal.Linear.Poly.add (-2) 1 (.num 7)
  IO.println s!"{← ppExpr (toExpr p)} : {← ppExpr (toTypeExpr Int.Internal.Linear.Poly)}"
