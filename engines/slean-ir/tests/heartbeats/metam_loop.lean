import Lean
open Lean Meta Elab Term

/-!
An interpreted `MetaM` loop that allocates through Lean's API (metavariables, assignment,
instantiation). Lean's C++ interpreter and slean-ir must charge the same heartbeats: v4.36.0
prints 21188.
-/

#eval show MetaM Unit from do
  let h0 <- IO.getNumHeartbeats
  let e := mkApp2 (mkConst ``Nat.add) (mkNatLit 1) (mkNatLit 2)
  for _ in [0:1000] do
    let m <- mkFreshExprMVar (mkConst ``Nat)
    m.mvarId!.assign e
    let _ <- instantiateMVars (mkApp2 (mkConst ``Nat.add) m m)
  let h1 <- IO.getNumHeartbeats
  IO.println s!"{h1 - h0}"
