import Lean
open Lean Elab Tactic
/-- `t` with info trees off, and how many goals the list holds after it. -/
elab "without_trees " t:tacticSeq : tactic => do
  withEnableInfoTree false do evalTactic t
  let gs ← getGoals
  logInfo m!"{gs.length} goals, {(← gs.filterM (·.isAssigned)).length} of them solved"
example : ∃ n : Nat, n = 3 := by
  refine ⟨?n, ?h⟩
  rotate_left
  without_trees rfl
example (p q : Prop) (hp : p) (hq : q) : p ∧ q := by
  constructor
  without_trees (exact hp)
  exact hq
/-- The state before a tactic, asked for with info trees off. -/
elab "initial_info" : tactic => do
  let size (m : MetavarContext) := m.decls.toList.length
  for on in [true, false] do
    withEnableInfoTree on do
      match ← (← mkInitialTacticInfo (← getRef)) with
      | .ofTacticInfo i => logInfo m!"trees {on}: {size i.mctxBefore} before, {size i.mctxAfter} after, goals {i.goalsBefore.length}"
      | _ => logInfo "?"
example : True := by
  initial_info
  trivial
