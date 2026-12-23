import Lean
/-!
A discharger that assigns a metavariable of the goal: Meta keeps the assignment, and so does the
native `simp`, which refused the discharger's answer and declined (spec 027 FR27).
-/
open Lean Meta Elab Tactic

def f (n : Nat) : Nat := n - 3

theorem f_eq (n : Nat) (h : n = 3) : f n = 0 := by subst h; rfl

/-- Closes `a = b` when `a` and `b` unify, assigning the metavariables `isDefEq` assigns. -/
def unifyDisch : Simp.Discharge := fun e => do
  let some (_, a, b) := e.eq? | return none
  if ← isDefEq a b then return some (← mkEqRefl a) else return none

elab "simp_unify" : tactic => do
  let thms ← ({} : SimpTheorems).addConst ``f_eq
  let ctx ← Simp.mkContext (simpTheorems := #[thms])
  let (r?, _) ← simpGoal (← getMainGoal) ctx (discharge? := some unifyDisch)
  match r? with
  | none => replaceMainGoal []
  | some (_, g) => replaceMainGoal [g]

example : ∃ n, f n = 0 := by
  apply Exists.intro
  simp_unify
  rfl

example : ∃ n, f n + f n = 0 := by
  apply Exists.intro
  simp_unify
  rfl
