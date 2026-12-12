import Lean
open Lean Meta

/-! instantiateMVarsProfiling against Lean: the instantiated result and its
`Meta.instantiateMVars` trace node (traced only around the call). -/

#eval show MetaM Unit from do
  let m ← mkFreshExprMVar (mkConst ``Nat) (userName := `x)
  m.mvarId!.assign (mkNatLit 7)
  let e ← mkAppM ``Nat.succ #[m]
  let r ← withOptions (fun o => o.setBool `trace.Meta.instantiateMVars true) do
    instantiateMVarsProfiling e
  IO.println s!"{← ppExpr r}"
  let r ← instantiateMVarsProfiling (mkNatLit 3)
  IO.println s!"{← ppExpr r}"
