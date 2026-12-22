import Lean
/-!
The `TacticM` API user tactics call (Lean/Elab/Tactic/Basic.lean, ElabTerm.lean): the goal list
(getGoals, setGoals, getMainGoal skipping assigned goals, getUnsolvedGoals, pruneSolvedGoals,
replaceMainGoal, appendGoals, pushGoal, popMainGoal), focus and focusAndDone, saveState and
restore, withMainContext, liftMetaTactic, closeMainGoal and its occurs-check error,
elabTermEnsuringType's mismatch error, tagUntaggedGoals, withoutRecover, and Tactic.run from
TermElabM.

spec 023 FR47: saveState and restore through the TacticM API.
-/
open Lean Elab Tactic Meta

def showGoals (label : String) : TacticM Unit := do
  let gs ← getGoals
  let tags ← gs.mapM fun g => return (← g.getTag)
  logInfo m!"{label}: {gs.length} goals {tags}"

example : True ∧ True ∧ True := by
  refine ⟨?a, ?b, ?c⟩
  run_tac do
    showGoals "after refine"
    let g ← getMainGoal
    g.assign (mkConst ``True.intro)
    showGoals "main goal assigned, still listed"
    logInfo m!"getMainGoal skips it: {(← getMainGoal) != g}"
    showGoals "getMainGoal pruned the front"
    let unsolved ← getUnsolvedGoals
    logInfo m!"unsolved: {unsolved.length}"
    let last ← popMainGoal
    appendGoals [last]
    showGoals "rotated with popMainGoal/appendGoals"
  all_goals trivial

example : True ∧ True := by
  constructor
  run_tac do
    let s ← saveState
    evalTactic (← `(tactic| trivial))
    showGoals "after trivial"
    s.restore  -- also rolls back the message logged since `s` was saved
    showGoals "after restore"
    focus do
      showGoals "inside focus"
      evalTactic (← `(tactic| trivial))
    showGoals "after focus"
  trivial

set_option linter.unusedVariables false in
example (n : Nat) (h : True) : True := by
  run_tac do
    let names : TacticM (List Name) := withMainContext do
      let lctx ← getLCtx
      return lctx.getFVars.toList.map fun e => (lctx.getFVar! e).userName
    logInfo m!"main context: {← names}"
    liftMetaTactic fun g => do
      let some d := (← g.getDecl).lctx.findFromUserName? `n | throwError "no n"
      return [← g.clear d.fvarId]
    logInfo m!"after liftMetaTactic clear: {← names}"
  exact h

example : True := by
  run_tac do
    try
      closeMainGoal `myTactic (mkMVar (← getMainGoal))
    catch ex => logInfo m!"closeMainGoal: {ex.toMessageData}"
    try
      discard <| elabTermEnsuringType (← `(Nat.zero)) (mkConst ``True)
    catch ex => logInfo m!"elabTermEnsuringType: {ex.toMessageData}"
  trivial

example : True := by
  run_tac do
    let g1 ← mkFreshExprMVar (mkConst ``True)
    let g2 ← mkFreshExprMVar (mkConst ``True)
    tagUntaggedGoals `parent `suffix [g1.mvarId!, g2.mvarId!]
    let g3 ← mkFreshExprMVar (mkConst ``True)
    tagUntaggedGoals `parent `suffix [g3.mvarId!]
    let tags ← [g1, g2, g3].mapM fun g => g.mvarId!.getTag
    logInfo m!"tagged: {tags}"
  trivial

-- Tactic.run from TermElabM: the goals it leaves are returned.
open Term in
elab "via_run" : term => do
  let mvar ← mkFreshExprMVar (mkConst ``True)
  let rest ← Tactic.run mvar.mvarId! (evalTactic (← `(tactic| skip)))
  logInfo m!"Tactic.run left {rest.length} goal(s)"
  let rest ← Tactic.run mvar.mvarId! (evalTactic (← `(tactic| trivial)))
  logInfo m!"Tactic.run left {rest.length} goal(s)"
  instantiateMVars mvar

example : True := via_run
