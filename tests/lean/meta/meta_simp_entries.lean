import Lean
open Lean Meta

/-! Lean.Meta.simp, simpCore and dsimp against Lean: the default methods, an explicit
discharger (not well behaved), statistics carried through, and dsimp's result. -/

#eval show MetaM Unit from do
  let ctx ← Simp.mkContext {} (simpTheorems := #[← getSimpTheorems]) (congrTheorems := ← getSimpCongrTheorems)
  let e ← mkAppM ``HAdd.hAdd #[mkNatLit 2, mkNatLit 0]
  let (r, stats) ← simp e ctx
  IO.println s!"simp: {← ppExpr r.expr} used={stats.usedTheorems.toArray.size}"
  let (r, s) ← simpCore e ctx #[← Simp.getSimprocs] (some fun _ => return none)
  IO.println s!"simpCore: {← ppExpr r.expr} steps={s.numSteps}"
  let (r, stats) ← dsimp e ctx
  IO.println s!"dsimp: {← ppExpr r} used={stats.usedTheorems.toArray.size}"
  let (r, _) ← simp (← mkAppM ``id #[e]) ctx #[] none stats
  IO.println s!"simp id: {← ppExpr r.expr}"
