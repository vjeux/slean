import Lean
open Lean Meta

/-! Simp.main, mainCore, dsimpMain and dsimpMainCore against Lean: results, statistics carried
through (used theorems), and a runtime exception (max recursion) caught as a nested `simp`
failure with `catchRuntime`. -/

#eval show MetaM Unit from do
  let e ← mkAppM ``HAdd.hAdd #[mkNatLit 2, mkNatLit 0]
  let ctx ← Simp.mkContext {} (simpTheorems := #[← getSimpTheorems])
  let (r, stats) ← Simp.main e ctx (methods := ← Simp.mkDefaultMethods)
  IO.println s!"main: {← ppExpr r.expr} used={stats.usedTheorems.toArray.size}"
  let (r, s) ← Simp.mainCore e ctx {} (← Simp.mkDefaultMethods)
  IO.println s!"mainCore: {← ppExpr r.expr} steps={s.numSteps}"
  let (r, stats) ← Simp.dsimpMain e ctx (methods := ← Simp.mkDefaultMethods)
  IO.println s!"dsimpMain: {← ppExpr r} used={stats.usedTheorems.toArray.size}"
  let (r, s) ← Simp.dsimpMainCore e ctx {} (← Simp.mkDefaultMethods)
  IO.println s!"dsimpMainCore: {← ppExpr r} steps={s.numSteps}"

set_option maxRecDepth 40 in
#eval show MetaM Unit from do
  let mut e := mkNatLit 0
  for _ in [0:60] do
    e ← mkAppM ``Nat.succ #[e]
  let ctx ← Simp.mkContext {} (simpTheorems := #[← getSimpTheorems])
  try
    let _ ← Simp.main e ctx (methods := ← Simp.mkDefaultMethods)
    IO.println "no exception"
  catch ex => IO.println s!"caught: {(← ex.toMessageData.toString).take 60}"
