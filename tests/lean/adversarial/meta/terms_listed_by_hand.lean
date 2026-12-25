import Lean
open Lean Meta Elab Tactic

/-!
spec 003 FR27: `Goal.exprs` as a program wrote it. `grind` lists each term once, when it makes the term's node; a program may list one twice, one that
has no node, or leave one out. slean keeps the terms in a store of its own, and what walks over the list (the printers, the models, the search for
equalities by the models, `grind`'s checks of its own state) meets what the program wrote, in its order. The output is reference Lean's.
-/

/-- what walks over the list -/
def look (goal : Grind.Goal) (a : Expr) : Grind.GrindM Unit := do
  logInfo m!"listed: {goal.exprs.toList}\nnext {goal.nextIdx}, nodes {goal.enodeMap.toList.length}, classes {goal.getEqcs} {goal.getEqcs (sort := true)}"
  let say (what : String) (x : MetaM MessageData) : MetaM Unit := do
    let r ← try x catch e => pure m!"error: {e.toMessageData}"
    logInfo m!"{what}: {r}"
  say "ppState" goal.ppState
  say "the model" (return m!"{(← Grind.Arith.Cutsat.mkModel goal).map fun (e, v) => (e, toString v)}")
  let r ← try
    let (r, goal) ← Grind.GoalM.run goal do
      Grind.checkInvariants true
      Grind.internalize (← Sym.shareCommon (mkApp (mkConst ``Nat.succ) a)) 3
      return (← Grind.getENode a).idx
    pure m!"{r}, listed then: {goal.exprs.toList}"
  catch e => pure m!"error: {e.toMessageData}"
  logInfo m!"going on: {r}"

/-- the goal that `grind` makes, changed, without its checks of its own state and with them -/
def withGoal (change : Grind.Goal → Expr → Grind.GrindM Grind.Goal) : TacticM Unit := do
  let mvarId ← getMainGoal
  let params ← Grind.mkDefaultParams {}
  for debug in [false, true] do withOptions (·.setBool `grind.debug debug) <| withoutModifyingMCtx do
    Grind.GrindM.runAtGoal mvarId params fun goal => do
      let some a := goal.exprs.toList.find? (·.isFVar) | throwError "no variable"
      look (← change goal a) a

example (a b c : Nat) (f : Nat → Nat) (h : a = b) (h2 : f a = c) (h3 : c < b) : f b = c := by
  run_tac withGoal fun goal _ => return goal
  -- one listed twice, and then one more
  run_tac withGoal fun goal a => return { goal with exprs := goal.exprs.push a }
  run_tac withGoal fun goal a => return { goal with exprs := (goal.exprs.push a).push a }
  -- one that has no node: a copy of one that has, and one that's new
  run_tac withGoal fun goal a => return { goal with exprs := goal.exprs.push (.fvar a.fvarId!) }
  run_tac withGoal fun goal a => return { goal with exprs := goal.exprs.push (← Sym.shareCommon (mkApp (mkConst ``Nat.succ) a)) }
  -- the last one left out, all left out, and all the other way round
  run_tac withGoal fun goal _ => return { goal with exprs := goal.exprs.pop }
  run_tac withGoal fun goal _ => return { goal with exprs := {} }
  run_tac withGoal fun goal _ => return { goal with exprs := goal.exprs.toArray.reverse.toPArray' }
  grind
