import Lean
open Lean Meta

/-! addPPExplicitToExposeDiff against Lean: differing implicit arguments made explicit, a
differing explicit argument, numeric literal types (`OfNat.ofNat`), universe levels, binder types
of foralls and lambdas, bodies under a binder, and `pp.explicit` disabling it. Also the error
messages that use it. -/

def show2 (p : Expr × Expr) : MetaM Unit := do
  IO.println s!"{← ppExpr p.1}  vs  {← ppExpr p.2}"

#eval show MetaM Unit from do
  -- implicit argument differs: @id Nat 1 vs @id Int 1
  show2 (← addPPExplicitToExposeDiff (← mkAppM ``id #[mkNatLit 1]) (← mkAppOptM ``id #[mkConst ``Int, ← mkAppOptM ``OfNat.ofNat #[mkConst ``Int, mkRawNatLit 1, none]]))
  -- explicit argument differs
  show2 (← addPPExplicitToExposeDiff (← mkAppM ``Nat.succ #[mkNatLit 1]) (← mkAppM ``Nat.succ #[mkNatLit 2]))
  -- numeric literal types
  show2 (← addPPExplicitToExposeDiff (mkNatLit 2) (← mkAppOptM ``OfNat.ofNat #[mkConst ``Int, mkRawNatLit 2, none]))
  -- universes
  show2 (← addPPExplicitToExposeDiff (mkConst ``PUnit [Level.one]) (mkConst ``PUnit [Level.zero.succ.succ]))
  -- forall binder types
  show2 (← addPPExplicitToExposeDiff (← mkArrow (mkConst ``Nat) (mkConst ``Nat)) (← mkArrow (mkConst ``Int) (mkConst ``Nat)))
  -- lambda bodies under a binder
  show2 (← addPPExplicitToExposeDiff (.lam `x (mkConst ``Nat) (mkApp (mkConst ``Nat.succ) (.bvar 0)) .default) (.lam `x (mkConst ``Nat) (mkNatLit 0) .default))
  -- pp.explicit disables
  withOptions (fun o => o.setBool `pp.explicit true) do
    show2 (← addPPExplicitToExposeDiff (← mkAppM ``id #[mkNatLit 1]) (← mkAppM ``id #[mkNatLit 2]))

example : (fun (x : Nat) => x) = (fun (x : Int) => x) := rfl
