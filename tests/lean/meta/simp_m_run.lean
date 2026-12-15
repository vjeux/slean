import Lean
open Lean Meta

/-! Simp.SimpM.run against Lean: the result and state of a SimpM action, the zeta-delta
variables recorded as used theorems, the numSteps trace, and an exception passing through. -/

set_option trace.Meta.Tactic.simp.numSteps true in
#eval show MetaM Unit from do
  withLetDecl `x (mkConst ``Nat) (mkNatLit 3) fun x => do
    let e ← mkAppM ``HAdd.hAdd #[x, mkNatLit 0]
    let ctx ← Simp.mkContext { zetaDelta := false } (simpTheorems := #[← getSimpTheorems])
    let ctx := ctx.setZetaDeltaSet (({} : FVarIdSet).insert x.fvarId!) (({} : FVarIdSet).insert x.fvarId!)
    let (r, s) ← Simp.SimpM.run ctx {} (← Simp.mkDefaultMethods) (Simp.simp e)
    IO.println s!"{← ppExpr r.expr} steps={s.numSteps} used={s.usedTheorems.toArray.size}"
    let (r, _) ← Simp.SimpM.run ctx {} (← Simp.mkDefaultMethods) (do return (← readThe Simp.Context).config.zetaDelta)
    IO.println s!"{r}"
    try
      let _ ← Simp.SimpM.run ctx {} {} (throwError "inside" : Simp.SimpM Unit)
    catch e => IO.println s!"caught: {← e.toMessageData.toString}"
