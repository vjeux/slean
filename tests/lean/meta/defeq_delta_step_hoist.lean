import Lean

/-!
spec 027 FR20: `isDefEqDeltaStep`'s `if t.isApp && s.isApp && (← tryHeuristic t s)` runs
`tryHeuristic` before it tests the condition (do-notation hoists the nested action), so on two
constants `I.{1} =?= I.{?u}` under a projection (`isDefEqProjDelta`) it unifies the universe
levels first and then unfolds both; and `isDefEqDeltaStep` traces no unfolding of its own. The
native `isDefEq`'s trace and the assignment are reference Lean's.
-/

open Lean Meta

universe u

structure Bundle where
  carrier : Type u

def I : Bundle.{u} := ⟨ULift.{u} Nat⟩

#eval show MetaM Unit from do
  let w ← mkFreshLevelMVar
  let a := mkProj ``Bundle 0 (mkConst ``I [Level.one])
  let b := mkProj ``Bundle 0 (mkConst ``I [w])
  let ok ← withOptions (fun o => (o.setBool `trace.Meta.isDefEq true).setBool `trace.Meta.isDefEq.delta true) <|
    isDefEq a b
  logInfo m!"{ok}: {← instantiateLevelMVars w}"
