import Lean
open Lean Meta Elab Tactic

set_option linter.unusedVariables false

/-! spec 022 FR15: `MVarId.cleanup` (Lean/Meta/Tactic/Cleanup.lean) collects the free variables
of the goal and of the hypotheses it keeps with `collectFVars`, which visits a shared subterm
once. The goal below has 2^64 subterms as a tree and 65 as a graph: a walk that does not keep
the visited set never ends. -/

/-- `n` nested `Nat.add e e`, each level sharing the one below. -/
def doubling (x : Expr) : Nat → Expr
  | 0 => x
  | n + 1 => let e := doubling x n; mkApp2 (mkConst ``Nat.add) e e

elab "cleanup_doubling " n:num : tactic => do
  let g ← getMainGoal
  g.withContext do
    let some x := (← getLCtx).findFromUserName? `x | throwError "no `x`"
    let e := doubling (mkFVar x.fvarId) n.getNat
    let m ← mkFreshExprSyntheticOpaqueMVar (← mkEq e e)
    let m' ← m.mvarId!.cleanup
    let kept ← m'.withContext do
      return (← getLCtx).foldl (init := #[]) fun acc d =>
        if d.isImplementationDetail then acc else acc.push d.userName
    logInfo m!"kept: {kept}"
    m'.assign (← mkEqRefl e)

example (x y : Nat) (hy : y = y) (hx : x = x) : True := by
  cleanup_doubling 64
  trivial
