import Lean
open Lean Meta

/-! Basic.lean's private forallTelescopeImp, forallBoundedTelescopeImp and fullApproxDefEqImp,
reached through forallTelescope, forallBoundedTelescope and fullApproxDefEq, against Lean:
telescopes over a dependent type with annotations, a bound below and above the arity, and a
higher-order unification problem that needs the approximations. -/

def T := ∀ (n : Nat) (_h : n > 0), (optParam Nat 3) → Fin n → Nat

#eval show MetaM Unit from do
  let ty := (← getConstInfo ``T).value!
  forallTelescope ty fun xs b => do
    IO.println s!"{xs.size} {← ppExpr b}"
  forallTelescope ty (cleanupAnnotations := true) fun xs b => do
    IO.println s!"{xs.size} {← xs.mapM fun x => do ppExpr (← inferType x)} {← ppExpr b}"
  for n in [0, 2, 10] do
    forallBoundedTelescope ty (some n) fun xs b => do
      IO.println s!"bounded {n}: {xs.size} {← ppExpr b}"
  let m ← mkFreshExprMVar (← mkArrow (mkConst ``Nat) (mkConst ``Nat))
  let lhs := mkApp m (mkNatLit 2)
  let ok ← fullApproxDefEq <| isDefEq lhs (mkNatLit 2)
  IO.println s!"{ok} {← ppExpr (← instantiateMVars m)}"
