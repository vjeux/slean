import Lean
open Lean Meta

/-- `Nat.rec` on `e` through the reductions `isDefEq`, `whnf`, `dsimp` and `simp` make. -/
def recOn (e : Expr) : MetaM Unit := do
  let nat := mkConst ``Nat
  let motive := mkLambda `n .default nat nat
  let step ← withLocalDeclD `n nat fun n => withLocalDeclD `ih nat fun ih =>
    mkLambdaFVars #[n, ih] n
  let r := mkApp4 (mkConst ``Nat.rec [1]) motive (mkNatLit 0) step e
  for t in [TransparencyMode.reducible, .instances, .default] do
    let r' ← withTransparency t <| whnf r
    let m ← mkFreshExprMVar nat
    let ok ← withTransparency t <| isDefEq m (mkApp (mkConst ``Nat.succ) r)
    let ok2 ← withTransparency t <| isDefEq (mkApp (.lam `x nat (.bvar 0) .default) r) (mkNatAdd (mkFVar (← getLCtx).lastDecl.get!.fvarId) (mkNatLit 5))
    let ctx ← Simp.mkContext (config := { iota := true, ground := false }) (simpTheorems := #[])
    let (d, _) ← withTransparency t <| dsimp r ctx
    let (s, _) ← withTransparency t <| simp r ctx
    logInfo m!"{e}: whnf {r'}, {ok} {← instantiateMVars m}, {ok2}, dsimp {d}, simp {s.expr}"

run_meta withLocalDeclD `a (mkConst ``Nat) fun a => do
  let nat := mkConst ``Nat
  let lit (n : Nat) := mkNatLit n
  let raw (n : Nat) := mkRawNatLit n
  let add (x y : Expr) := mkNatAdd x y
  recOn (add a (lit 2))
  recOn (add a (raw 2))
  recOn (add a (← mkAppM ``HMul.hMul #[lit 2, lit 3]))
  recOn (add a (← mkAppM ``HSub.hSub #[lit 5, lit 3]))
  recOn (add a (← mkAppM ``HSub.hSub #[lit 3, lit 5]))
  recOn (add a (← mkAppM ``HDiv.hDiv #[lit 7, lit 2]))
  recOn (add a (← mkAppM ``HMod.hMod #[lit 7, lit 4]))
  recOn (add a (← mkAppM ``HPow.hPow #[lit 2, lit 5]))
  recOn (add a (mkApp2 (mkConst ``Nat.mul) (lit 2) (lit 3)))
  recOn (add a (mkApp2 (mkConst ``Nat.pow) (lit 2) (lit 3)))
  recOn (add a (.mdata {} (lit 2)))
  recOn (add (.mdata {} (add a (lit 2))) (lit 3))
  recOn (add a (lit (2 ^ 70)))
  recOn (add a (add (lit (2 ^ 63)) (lit (2 ^ 63))))
  recOn (.mdata {} (add a (lit 2)))
  recOn (mkApp (mkConst ``Nat.succ) (add a (lit 0)))
  recOn (add a (lit 0))
  recOn (add a (mkConst ``Nat.zero))
  recOn (add a (mkApp (mkConst ``Nat.succ) (mkConst ``Nat.zero)))
  let m ← mkFreshExprMVar nat
  m.mvarId!.assign (lit 4)
  recOn (add a m)
  let i ← mkFreshExprMVar (← mkAppM ``HAdd #[nat, nat, nat])
  i.mvarId!.assign Nat.mkInstHAdd
  recOn (mkApp6 (mkConst ``HAdd.hAdd [0, 0, 0]) nat nat nat i a (lit 4))
  let s ← mkFreshExprMVar (← mkArrow nat nat)
  s.mvarId!.assign (mkConst ``Nat.succ)
  recOn (.app s (add a (lit 1)))
  recOn (add a (← mkAppM ``HPow.hPow #[lit 2, lit 300]))
  withConfig (fun c => { c with offsetCnstrs := false }) do
    recOn (add a (lit 2))
