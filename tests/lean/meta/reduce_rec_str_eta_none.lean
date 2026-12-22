-- Regression test for spec 027 FR20:
-- `reduce_rec` must run `whnf` on `string_lit_to_constructor` (`Expr.toCtorIfLit`,
-- Lean/Meta/WHNF.lean), so `String` recursors (e.g. `String.decEq` inside `SolveOverlap`
-- under `etaStruct := .none`, hit on `Cedar.SymCC.Decoder`) reduce even when structure eta
-- is disabled.

inductive SExpr where
  | symbol (s : String)
  | sexpr (xs : List SExpr)

mutual
def decLit : SExpr → Nat
  | .symbol _ => 1
  | .sexpr xs => decCon xs
termination_by s => sizeOf s

private def decCon : List SExpr → Nat
  | [.symbol "as", .symbol "none"] => 1
  | [.symbol "some", x] => decLit x
  | _ => 3
termination_by xs => sizeOf xs
end

example : decLit (.sexpr [.symbol "as", .symbol "none"]) = 1 := by simp [decLit, decCon]
example : decLit (.sexpr [.symbol "some", .symbol "x"]) = 1 := by simp [decLit, decCon]
example : decLit (.sexpr []) = 3 := by simp [decLit, decCon]
