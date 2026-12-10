import Lean
open Lean Meta

/-! Simp's mkDefaultMethods, mkDefaultMethodsCore, mkMethods, mkSEvalMethods and mkSEvalContext
against Lean: simplifying with the default methods (with and without simprocs), with methods
built from an explicit discharger, and with the `seval` methods and context. -/

def runSimp (e : Expr) (methods : Simp.Methods) (ctx : Simp.Context) : MetaM Unit := do
  let (r, _) ← Simp.main e ctx (methods := methods)
  IO.println s!"{← ppExpr r.expr} (proof: {r.proof?.isSome}) wellBehaved={methods.wellBehavedDischarge}"

#eval show MetaM Unit from do
  let e ← mkAppM ``HAdd.hAdd #[mkNatLit 2, mkNatLit 3]
  let ctx ← Simp.mkContext {} (simpTheorems := #[← getSimpTheorems]) (congrTheorems := ← getSimpCongrTheorems)
  runSimp e (← Simp.mkDefaultMethods) ctx
  runSimp e (Simp.mkDefaultMethodsCore {}) ctx
  runSimp e (Simp.mkMethods #[← Simp.getSimprocs] (fun _ => return none) false) ctx
  runSimp e (← Simp.mkSEvalMethods) (← Simp.mkSEvalContext)

set_option simprocs false in
#eval show MetaM Unit from do
  let e ← mkAppM ``HAdd.hAdd #[mkNatLit 2, mkNatLit 3]
  let ctx ← Simp.mkContext {} (simpTheorems := #[← getSimpTheorems])
  runSimp e (← Simp.mkDefaultMethods) ctx
