import Lean
open Lean Meta Simp
class C (_α : Type) : Prop where
  h : True
def f (_α : Type) (n : Nat) : Nat := n
theorem f_eq (α : Type) [C α] (n : Nat) : f α n = n := rfl
@[reducible] def F : Bool → Type | true => Nat | false => Bool
def mark (n : Nat) : Nat := n

/-! `simp` on a term with the metavariable `?b`, which a simproc assigns at `mark _`: queries under
binders whose types mention it, before and after. -/
run_meta do
  let b ← mkFreshExprMVar (mkConst ``Bool)
  let proc (e : Expr) : SimpM Simp.Step := do
    unless ← b.mvarId!.isAssigned do b.mvarId!.assign (mkConst ``Bool.true)
    return .visit { expr := e.appArg! }
  let mut thms : SimpTheorems := {}
  thms ← thms.addConst ``f_eq
  let ctx ← Simp.mkContext (simpTheorems := #[thms]) (congrTheorems := ← getSimpCongrTheorems)
  let procs := ({} : Simprocs).addCore #[.const ``mark 1, .star] `proc (post := false) (.inl proc)
  let under (n : Nat) := mkLambda `i .instImplicit (mkApp (mkConst ``C) (mkApp (mkConst ``F) b)) (mkApp2 (mkConst ``f) (mkConst ``Nat) (mkNatLit n))
  let both (n k : Nat) := mkLambda `i .instImplicit (mkApp (mkConst ``C) (mkApp (mkConst ``F) b))
    (mkApp2 (mkConst ``Nat.add) (mkApp2 (mkConst ``f) (mkConst ``Nat) (mkNatLit n))
      (mkApp2 (mkConst ``Nat.add) (mkApp (mkConst ``mark) (mkNatLit k)) (mkApp2 (mkConst ``f) (mkConst ``Nat) (mkNatLit k))))
  for e in [← mkAppM ``Prod.mk #[under 1, ← mkAppM ``Prod.mk #[mkApp (mkConst ``mark) (mkNatLit 2), under 3]], both 1 2] do
    let s ← saveState
    let (r, _) ← Simp.main e ctx (methods := Simp.mkDefaultMethodsCore #[procs])
    let shown ← ppExpr r.expr
    s.restore
    logInfo m!"{shown}"
