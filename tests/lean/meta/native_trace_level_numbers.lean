import Lean

/-!
spec 027 FR20: a native isDefEq's trace names each universe metavariable by its own declaration's
index (`?u.1`), not by the counter at the question. The output is reference Lean's.
-/

open Lean Meta

#eval show MetaM Unit from do
  let us ← (List.range 4).mapM fun _ => mkFreshLevelMVar
  withOptions (fun o => o.setBool `trace.Meta.isDefEq true) do
    for u in us do
      let _ ← isDefEq (mkSort (.succ u)) (mkSort .one)
    let _ ← isDefEq (mkSort (← mkFreshLevelMVar)) (mkSort .one)
