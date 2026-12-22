import Lean
open Lean Meta

/-! mkLevelErrorMessage and mkLevelStuckErrorMessage against Lean: a postponed universe
constraint without a unification context, and one with a context whose sides mention its
universe metavariables (shown with `pp.universes`, with their types). -/

#eval show MetaM Unit from do
  let u ← mkFreshLevelMVar
  let v ← mkFreshLevelMVar
  let e1 : PostponedEntry := { ref := .missing, lhs := mkLevelSucc (mkLevelParam `w), rhs := mkLevelParam `z, ctx? := none }
  IO.println (← (← mkLevelErrorMessage e1).toString)
  IO.println (← (← mkLevelStuckErrorMessage e1).toString)
  let lhs := mkSort (mkLevelSucc u)
  let rhs := mkSort v
  let ctx : DefEqContext := { lhs, rhs, lctx := ← getLCtx, localInstances := ← getLocalInstances }
  let e2 : PostponedEntry := { ref := .missing, lhs := mkLevelSucc u, rhs := v, ctx? := some ctx }
  IO.println (← (← mkLevelErrorMessage e2).toString)
  let other ← mkFreshLevelMVar
  let ctx3 : DefEqContext := { lhs := mkConst ``List [u], rhs := mkConst ``List [other], lctx := ← getLCtx, localInstances := ← getLocalInstances }
  let e3 : PostponedEntry := { ref := .missing, lhs := u, rhs := mkLevelSucc u, ctx? := some ctx3 }
  IO.println (← (← mkLevelStuckErrorMessage e3).toString)
