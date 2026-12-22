import Lean
open Lean Meta

/-!
spec 027 FR21: `kabstract` answered by one native question: occurrences selected and excluded,
a free-variable pattern, a pattern with metavariables (the first instance's assignment kept, as
Meta keeps it), candidates under binders, a `let`-headed candidate, and no instance.
-/

def showAbst (e p : Expr) (occs : Occurrences := .all) : MetaM Unit := do
  let r ← kabstract e p occs
  logInfo m!"{r.hasLooseBVars}: {mkLambda `x .default (← inferType p) r}"

run_meta do
  let n := mkNatLit 2
  let e ← mkAppM ``HAdd.hAdd #[n, ← mkAppM ``HAdd.hAdd #[n, n]]
  showAbst e n
  showAbst e n (.pos [2])
  showAbst e n (.neg [1, 3])
  showAbst e (mkNatLit 5)

run_meta do
  withLocalDeclD `a (mkConst ``Nat) fun a => do
    let e ← mkAppM ``HAdd.hAdd #[a, ← mkAppM ``HMul.hMul #[a, a]]
    showAbst e a
    showAbst e a (.pos [3])

run_meta do
  let m ← mkFreshExprMVar (mkConst ``Nat)
  let p ← mkAppM ``Nat.succ #[m]
  let e ← mkAppM ``HAdd.hAdd #[← mkAppM ``Nat.succ #[mkNatLit 1], ← mkAppM ``Nat.succ #[mkNatLit 2]]
  showAbst e p
  logInfo m!"assigned: {← instantiateMVars m}"

run_meta do
  let e := mkLambda `y .default (mkConst ``Nat) (mkApp (mkConst ``Nat.succ) (mkApp (mkConst ``Nat.succ) (mkNatLit 0)))
  showAbst e (mkApp (mkConst ``Nat.succ) (mkNatLit 0))

run_meta do
  let v := mkConst ``Nat.succ
  let e := mkApp (mkLet `f (← inferType v) v (mkBVar 0)) (mkNatLit 3)
  showAbst e (mkApp (mkConst ``Nat.succ) (mkNatLit 3))
