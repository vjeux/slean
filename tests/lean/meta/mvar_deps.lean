import Lean
open Lean Meta

/-! MVarId.getMVarDependencies against Lean: metavariables in a goal's type and in its local
context (types and let values), transitively, and the delayed-assignment case with and without
includeDelayed. -/

def showDeps (g : MVarId) (includeDelayed := false) : MetaM Unit := do
  let deps ← g.getMVarDependencies includeDelayed
  let names ← deps.toList.mapM fun m => return s!"{(← m.getDecl).userName}"
  IO.println s!"{names.toArray.qsort (· < ·)}"

#eval show MetaM Unit from do
  let α ← mkFreshExprMVar (mkSort Level.one) (userName := `α)
  let a ← mkFreshExprMVar α (userName := `a)
  let p ← mkFreshExprMVar (← mkArrow α (mkSort Level.zero)) (userName := `p)
  let g ← mkFreshExprMVar (mkApp p a) (userName := `g)
  showDeps g.mvarId!
  -- a goal with a local let whose value mentions a metavariable
  let v ← mkFreshExprMVar (mkConst ``Nat) (userName := `v)
  let g2 ← withLetDecl `x (mkConst ``Nat) v fun x => do
    let g2 ← mkFreshExprMVar (← mkEq x x) (userName := `g2)
    return g2
  showDeps g2.mvarId!
  -- delayed assignment through mkLambdaFVars over a goal in an extended context
  let h ← withLocalDeclD `n (mkConst ``Nat) fun n => do
    let body ← mkFreshExprMVar (← mkEq n n) (userName := `body)
    mkLambdaFVars #[n] body
  let outer ← mkFreshExprMVar (← inferType h) (userName := `outer)
  outer.mvarId!.assign h
  let gh ← mkFreshExprMVar (← mkEq h h) (userName := `gh)
  showDeps gh.mvarId!
  showDeps gh.mvarId! (includeDelayed := true)
