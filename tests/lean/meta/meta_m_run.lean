import Lean
open Lean Meta

/-! MetaM.run and MetaM.run' against Lean: a MetaM action run from CoreM with the default and
with a given state (its metavariable context kept), the final state returned, and an exception
propagated. -/

#eval show CoreM Unit from do
  let (n, s) ← (do
    let m ← mkFreshExprMVar (mkConst ``Nat)
    m.mvarId!.assign (mkNatLit 4)
    return (← instantiateMVars m).nat?.getD 0 : MetaM Nat).run
  IO.println s!"value {n}, mvars in final state: {s.mctx.decls.toList.length}"
  let n2 ← (do return (← getMCtx).decls.toList.length : MetaM Nat).run' {} s
  IO.println s!"run' with that state: {n2}"
  try
    discard <| (throwError "boom" : MetaM Nat).run'
  catch e => IO.println s!"error: {← e.toMessageData.toString}"
