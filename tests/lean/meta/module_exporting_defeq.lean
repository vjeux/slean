module
public import Lean
public section

/-!
spec 027 FR20: `GlueSession::continue_session` must check `env.is_exporting()` alongside
`env.base` and `env.async_consts_map`, so switching between `withExporting` (where a
`public section` definition's body is hidden) and `withoutExporting` (where its body is visible
inside theorem proofs) never reuses the exporting axiom view from the previous question.
-/

namespace ModuleExportingDefEqTest

protected def findX (n : Nat) : { k : Nat // k = n } := ⟨n, rfl⟩
protected def find (n : Nat) : Nat := (ModuleExportingDefEqTest.findX n).1

open Lean Meta in
#eval show MetaM Unit from do
  let e1 := mkApp (mkConst ``ModuleExportingDefEqTest.find) (mkNatLit 0)
  let e2 := mkProj ``Subtype 0 (mkApp (mkConst ``ModuleExportingDefEqTest.findX) (mkNatLit 0))
  let r1 ← withExporting (isDefEq e1 e2)
  let r2 ← withoutExporting (isDefEq e1 e2)
  let r3 ← withExporting (isDefEq e1 e2)
  IO.println s!"withExporting={r1} withoutExporting={r2} withExportingAgain={r3}"

end ModuleExportingDefEqTest
