import Lean
/-!
spec 027 FR55: a term whose head is a free variable no local context has. Lean throws "unknown free variable" in every
reduction and comparison that looks at the variable, 98 answers; `whnf` gave such a term back and `isDefEq` said `false`.
-/
open Lean Meta

/-- What Meta says of terms whose head is a free variable the context hasn't. -/
def said (what : String) (e : Expr) (x : MetaM Expr) : MetaM Unit := do
  let r ← try pure (← x).dbgToString catch ex => pure s!"error: {← ex.toMessageData.toString}"
  IO.println s!"{what} {e.dbgToString}: {r}"
run_meta do
  let x := Expr.fvar ⟨`nowhere⟩
  let one := mkRawNatLit 1
  let md := mkApp (.mdata {} x) one
  for e in [x, mkApp x one, md, .mdata {} x, mkApp (.mdata {} (mkApp x one)) one, .proj ``Prod 0 x, .letE `y (mkConst ``Nat) one x false] do
    said "whnf" e (whnf e)
    said "whnfCore" e (whnfCore e)
    said "whnfR" e (whnfR e)
    said "whnfI" e (whnfI e)
    said "whnfD" e (whnfD e)
    said "inferType" e (inferType e)
    said "e =?= 1" e do return toExpr (← isDefEq e one)
    said "1 =?= e" e do return toExpr (← isDefEq one e)
    said "e =?= e" e do return toExpr (← isDefEq e e)
    said "e =?= e'" e do return toExpr (← isDefEq e (.mdata {} e))
    said "isProp" e do return toExpr (← isProp e)
    said "isProof" e do return toExpr (← isProof e)
    said "isType" e do return toExpr (← isType e)
    said "unfoldDefinition?" e do return (← unfoldDefinition? e).getD (mkConst `none)
