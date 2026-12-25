import Lean
/-!
spec 002 FR36: the tables of `grind`'s order solver as a program reads them after `grind` has run: lists of pairs, in the order in which the paths were
found.
-/
open Lean Meta Grind
/-- what a program reads out of the order solver's state after `grind` has run -/
elab "order_state" : tactic => Elab.Tactic.withMainContext do
  let g ← Elab.Tactic.getMainGoal
  let params ← mkDefaultParams {}
  let r ← withoutModifyingMCtx <| GrindM.run (params := params) do
    let goal ← processHypotheses (← mkGoalCore g)
    let s ← Order.orderExt.getStateCore goal
    let ws (l : AssocList Nat Order.Weight) := l.toList.map fun (a, b) => (a, b.k)
    return s!"{s.structs.map fun s => (s.nodes.size, s.targets.toList.map ws, s.sources.toList.map ws, s.proofs.toList.map fun l => l.toList.map (·.1))}"
  logInfo r
example (a b c d : Int) (_ : a ≤ b) (_ : b ≤ c + 2) (_ : c < d) : True := by order_state; trivial
