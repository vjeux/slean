import Lean
open Lean Meta

/-! spec 004 FR3 (meta-match batch 22): the `MonadMCtx`-generic dependency tests
`exprDependsOn'`, `localDeclDependsOn'`, `localDeclDependsOnPred` and `findExprDependsOn`, for
free variables, unassigned and assigned metavariables, and non-variables. -/

#eval show MetaM Unit from do
  withLocalDeclD `x (mkConst ``Nat) fun x => do
  withLocalDeclD `y (mkConst ``Nat) fun y => do
  withLocalDeclD `h (← mkEq x x) fun h => do
    let m ← mkFreshExprMVar (mkConst ``Nat)
    let e ← mkAppM ``Nat.add #[x, m]
    IO.println s!"{← exprDependsOn' e x} {← exprDependsOn' e y} {← exprDependsOn' e m} \
      {← exprDependsOn' e (mkConst ``Nat.zero)}"
    m.mvarId!.assign y
    IO.println s!"{← exprDependsOn' e y} {← exprDependsOn' e m} {← exprDependsOn' e x}"
    let d ← h.fvarId!.getDecl
    IO.println s!"{← localDeclDependsOn' d x} {← localDeclDependsOn' d y} \
      {← localDeclDependsOn' d (mkConst ``Nat.zero)}"
    IO.println s!"{← localDeclDependsOnPred d (pf := fun _ => true)} \
      {← localDeclDependsOnPred d (pf := (· == y.fvarId!))}"
    IO.println s!"{← findExprDependsOn e (pf := (· == y.fvarId!))} \
      {← findExprDependsOn e (pm := fun _ => true)}"
    let m2 ← mkFreshExprMVar (mkConst ``Nat)
    let e2 ← mkAppM ``Nat.succ #[m2]
    IO.println s!"{← findExprDependsOn e2 (pm := fun _ => true)} {← exprDependsOn' e2 m2}"
