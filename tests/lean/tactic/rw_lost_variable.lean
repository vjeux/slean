import Lean

/-!
spec 027 FR21: `rw` over a hypothesis whose type names a variable the local context has lost (a
tactic moved the hypothesis out of its scope, as in Mathlib's `Associates.map_prime_of_factor_orderIso`)
takes the hypothesis's type as declared, in the motive's check too. The output is reference Lean's.
-/

open Lean Meta Elab Tactic

example (a b : Nat) (q : a = b) (P : 0 < 1 → Nat) (p : 0 < 1) (g : Nat → 0 < P p → Nat)
    (hp : 0 < P p) : g a hp = 0 := by
  run_tac
    let goal ← getMainGoal
    goal.withContext do
      let p ← getFVarFromUserName `p
      let q := mkIdent `q
      for rule in [← `(tactic| rw [$q:ident]), ← `(tactic| simp only [$q:ident])] do
        withLCtx ((← getLCtx).erase p.fvarId!) (← getLocalInstances) do
          let new ← mkFreshExprSyntheticOpaqueMVar (← goal.getType)
          try
            for g in ← Tactic.run new.mvarId! (evalTactic rule) do
              logInfo m!"{rule}: {← g.getType}"
          catch ex => logInfo m!"{rule} failed: {ex.toMessageData}"
  sorry
