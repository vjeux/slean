import Lean
open Lean Meta

/-! liftMkBindingM's binder builders: mkForallFVars/mkLambdaFVars (used-only, let handling, eta),
mkLetFVars, abstractM/abstractRangeM, collectForwardDeps and elimMVarDeps, against Lean. -/

#eval show MetaM Unit from do
  withLocalDeclD `a (mkConst ``Nat) fun a => withLocalDeclD `b (mkConst ``Nat) fun b =>
  withLetDecl `c (mkConst ``Nat) (mkNatLit 3) fun c => do
    let body ← mkAppM ``HAdd.hAdd #[a, c]
    IO.println s!"{← ppExpr (← mkForallFVars #[a, b] (← mkEq body b))}"
    IO.println s!"{← ppExpr (← mkForallFVars #[a, b, c] (← mkEq body b) (usedOnly := true))}"
    IO.println s!"{← ppExpr (← mkLambdaFVars #[a, c] body)}"
    IO.println s!"{← ppExpr (← mkLambdaFVars #[a, c] body (usedLetOnly := false))}"
    IO.println s!"{← ppExpr (← mkLetFVars #[c] body)}"
    let f ← mkAppM ``Nat.succ #[a]
    IO.println s!"{← ppExpr (← mkLambdaFVars #[a] (mkApp (mkConst ``Nat.succ) a) (etaReduce := true))} {← ppExpr f}"
    let m ← mkFreshExprMVar (mkConst ``Nat)
    let e ← mkAppM ``HAdd.hAdd #[a, m]
    IO.println s!"{(← e.abstractM #[a]).hasLooseBVars} {(← e.abstractRangeM 0 #[a]).hasLooseBVars}"
    let deps ← collectForwardDeps #[a] false
    IO.println s!"{← deps.mapM fun x => return (← x.fvarId!.getDecl).userName}"
    IO.println s!"{← ppExpr (← elimMVarDeps #[b] e)}"
