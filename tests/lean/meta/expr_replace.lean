import Lean
open Lean

/-! Util.ReplaceExpr's `Expr.replace` (the runtime's `lean_replace_expr`), against Lean: a
replacement under binders and inside a shared subterm, a replacement that stops descent, and no
match at all. -/

#eval show MetaM Unit from do
  let x := mkConst `x
  let shared := mkApp2 (mkConst `f) x x
  let e := mkLambda `y .default (mkConst `Nat) (mkApp2 (mkConst `g) shared shared)
  let r := e.replace fun s => if s == x then some (mkNatLit 7) else none
  IO.println s!"{← Meta.ppExpr r}"
  let r2 := e.replace fun s => if s.isAppOfArity `f 2 then some (mkConst `stop) else none
  IO.println s!"{← Meta.ppExpr r2}"
  let r3 := e.replace fun _ => none
  IO.println s!"{r3 == e}"
