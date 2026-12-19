import Lean
open Lean Meta

/-! Meta.withRestoreOrSaveFull against Lean: without a reusable result the action runs and its
value comes back with the saved state; given that result, the action does not run and the saved
Meta/Core state (a metavariable assignment, an environment change) is restored. -/

#eval show MetaM Unit from do
  let mvar ← mkFreshExprMVar (mkConst ``Nat)
  let (v, saved) ← withRestoreOrSaveFull none do
    mvar.mvarId!.assign (mkNatLit 7)
    IO.println "ran"
    return (42 : Nat)
  IO.println s!"value {v}, assigned: {← mvar.mvarId!.isAssigned}"
  -- undo the assignment, then reuse the saved result
  modifyMCtx fun mctx => { mctx with eAssignment := mctx.eAssignment.erase mvar.mvarId! }
  IO.println s!"after undo: {← mvar.mvarId!.isAssigned}"
  let (v2, _) ← withRestoreOrSaveFull (some (v, saved)) do
    IO.println "should not run"
    return (0 : Nat)
  IO.println s!"reused value {v2}, assigned again: {← mvar.mvarId!.isAssigned}"
