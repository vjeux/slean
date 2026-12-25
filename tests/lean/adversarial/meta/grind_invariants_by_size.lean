import Lean
/-! `grind`'s check of its own state on lists of terms put together by hand: it asks `exprs[i]` for each `i` below `exprs.size`, whatever is there. -/
open Lean Meta Grind
def atGoal (x : GoalM String) (config : Grind.Config := {}) : MetaM String := do
  let g ← mkFreshExprMVar (mkConst ``True)
  let params ← mkDefaultParams config
  withoutModifyingMCtx <| GrindM.run (params := params) do
    let goal ← mkGoalCore g.mvarId!
    return (← x.run goal).1
set_option grind.debug true
run_meta do
  for expensive in [true, false] do
    for size in [0, 1, 2, 5, 6, 7, 8, 9, 40] do for twice in [true, false] do
      let r ← try atGoal do
          modify fun g => { g with exprs := { (if twice then g.exprs.push (g.exprs.get! 0) else g.exprs) with size } }
          checkInvariants (expensive := expensive); return s!"ok {(← get).exprs.toList.length}"
        catch e => pure s!"error: {← e.toMessageData.toString}"
      IO.println s!"{expensive} {size} {twice}: {r}"
