import Lean
open Lean Meta

/-! ReduceEval's monomorphic instances, which the module holds as globals (spec 002 FR16), against
Lean: each evaluates a closed term after whnf, or throws "failed to evaluate". -/

#eval show MetaM Unit from do
  let n : Nat ← reduceEval (← mkAppM ``Nat.add #[mkNatLit 2, mkNatLit 3])
  let s : String ← reduceEval (mkStrLit "hi")
  let nm : Name ← reduceEval (toExpr `Foo.bar)
  let b : Bool ← reduceEval (mkConst ``true)
  let bi : BinderInfo ← reduceEval (mkConst ``BinderInfo.instImplicit)
  let l : Literal ← reduceEval (toExpr (Literal.natVal 9))
  let mv : MVarId ← reduceEval (mkApp (mkConst ``MVarId.mk) (toExpr `m))
  let lmv : LevelMVarId ← reduceEval (mkApp (mkConst ``LevelMVarId.mk) (toExpr `u))
  let fv : FVarId ← reduceEval (mkApp (mkConst ``FVarId.mk) (toExpr `x))
  IO.println s!"{n} {s} {nm} {b} {repr bi} {repr l} {mv.name} {lmv.name} {fv.name}"
  try
    let _ : Nat ← reduceEval (mkConst ``Nat.succ)
  catch ex => IO.println (← ex.toMessageData.toString)
