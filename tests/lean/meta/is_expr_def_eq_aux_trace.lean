import Lean

/-!
spec 027 FR59: what `isExprDefEqAux` traces, asked by a program itself, shows the metavariables as they were when it began, and not
what it gave them. The output is reference Lean's.
-/

open Lean Meta

/-- What `k` answers, or how it ends, and what it traces. -/
def traced (k : MetaM Bool) : MetaM Unit := do
  let answer ← tryCatchRuntimeEx (toString <$> withOptions (·.setBool `trace.Meta.isDefEq true) k)
    fun e => return if e.isMaxRecDepth then "maximum recursion depth" else "another exception"
  let said ← (← getTraces).toList.mapM fun e => e.msg.toString
  IO.println s!"{answer}: {said}"
  setTraceState {}

run_meta traced do
  let u ← mkFreshLevelMVar
  isExprDefEqAux (mkSort u) (mkSort .zero)
run_meta traced do
  let u ← mkFreshLevelMVar
  checkpointDefEq (isExprDefEqAux (mkSort u) (mkSort .zero))
run_meta traced do
  let m ← mkFreshExprMVar (mkConst ``Nat)
  isExprDefEqAux m (mkConst ``Nat.zero)
run_meta traced do
  let m ← mkFreshExprMVar (mkConst ``Nat)
  isExprDefEqAux (← mkAppM ``Prod.mk #[m, mkNatLit 0]) (← mkAppM ``Prod.mk #[mkNatLit 2, mkNatLit 1])
-- a question that throws, once it has assigned something
run_meta traced do
  let m ← mkFreshExprMVar (mkConst ``Nat)
  let twenty ← mkAppM ``List.length #[← mkAppM ``List.replicate #[mkNatLit 20, mkConst ``true]]
  let (left, right) := (← mkAppM ``Prod.mk #[m, twenty], ← mkAppM ``Prod.mk #[mkNatLit 2, mkNatLit 20])
  setTraceState {}
  withTheReader Core.Context (fun c => { c with currRecDepth := 0, maxRecDepth := 14 }) do isExprDefEqAux left right
