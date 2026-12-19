import Lean

/-!
`Core.withCurrHeartbeats` from monads over `CoreM` (Lean/CoreM.lean: `controlAt CoreM fun runInBase
=> withCurrHeartbeatsImp (runInBase x)`): the action's value and state changes come back, and
its heartbeat budget counts from the current heartbeats (spec 001 FR1).
-/

open Lean Meta Elab Term

#eval show MetaM Unit from do
  let r ← Core.withCurrHeartbeats (m := MetaM) (pure 42)
  IO.println r

#eval show MetaM Unit from do
  let n ← Core.withCurrHeartbeats (m := MetaM) do
    let m ← mkFreshExprMVar (mkConst ``Nat)
    return m.isMVar
  IO.println n

#eval show TermElabM Unit from do
  let e ← Core.withCurrHeartbeats (m := TermElabM) (elabTerm (← `(1 + 1)) none)
  IO.println (← ppExpr (← instantiateMVars e))
