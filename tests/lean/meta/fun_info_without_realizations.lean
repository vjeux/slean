import Lean
open Lean Meta

/-! `getFunInfo` of an imported constant realizes it (`realizeValue`), and throws in an environment without the imports'
realization context (spec 027 FR64): one of `Meta`'s exceptions, which `try … catch` in a tactic's own code catches. -/

def thrown (ask : MetaM α) (show_ : α → String) : MetaM Unit := do
  try logInfo (show_ (← ask)) catch ex => logInfo m!"throws {ex.toMessageData}"

def bare (x : MetaM α) : MetaM α := do
  let env ← getEnv
  withEnv (Environment.ofKernelEnv env.toKernelEnv) x

def f := mkApp (mkConst ``Nat.succ) (mkNatLit 1)
def nil : Expr := mkApp (mkConst ``List.nil [0]) (mkConst ``Nat)

run_meta bare <| thrown (getFunInfo (mkConst ``List.map [0, 0])) fun i => s!"{i.paramInfo.size}"
run_meta bare <| thrown (getFunInfo (mkConst ``Nat.succ)) fun i => s!"{i.paramInfo.size}"
run_meta bare do
  let m ← mkFreshExprMVar (mkConst ``Nat)
  thrown (isDefEq (mkApp2 (mkConst ``List.cons [0]) (mkConst ``Nat) (mkNatLit 1)) (mkApp2 (mkConst ``List.cons [0]) (mkConst ``Nat) m)) toString
run_meta bare <| thrown (do mkCongrFun (← mkEqRefl (mkConst ``Nat.succ)) (mkNatLit 1)) (fun _ => "a proof")
run_meta bare <| thrown (do mkCongr (← mkEqRefl (mkConst ``Nat.succ)) (← mkEqRefl (mkNatLit 1))) (fun _ => "a proof")
run_meta bare <| thrown (do
  let ctx ← Simp.mkContext {} (simpTheorems := #[← getSimpTheorems]) (congrTheorems := ← getSimpCongrTheorems)
  let e := mkApp3 (mkConst ``List.append [0]) (mkConst ``Nat) nil nil
  return (← simp e ctx).1.expr) fun e => s!"{e}"
run_meta bare <| thrown (do
  let ctx ← Simp.mkContext {} (simpTheorems := #[← getSimpTheorems])
  let x ← mkFreshExprMVar (mkConst ``Nat)
  let e := mkApp3 (mkConst ``List.cons [0]) (mkConst ``Nat) (mkApp2 (mkConst ``Nat.add) x (mkNatLit 0)) nil
  return (← simp e ctx).1.expr) fun e => s!"{e.getAppFn}"
run_meta bare <| thrown (whnf (mkApp3 (mkConst ``List.append [0]) (mkConst ``Nat) nil nil)) fun e => s!"{e.getAppFn}"
run_meta bare <| thrown (kabstract (mkApp f nil) f) fun e => s!"{e.hasLooseBVars}"
run_meta bare <| thrown (synthInstance? (mkApp (mkConst ``Inhabited [1]) (mkConst ``Nat))) fun e => s!"{e}"
