import Lean
open Lean Meta

/-! Simp.mkCongrSimp? against Lean: the congruence theorem simp builds for a function with a
dependent argument, none for functions whose arguments are all rewritable by `Eq`, and the
cache (the second call returns the cached theorem). -/

def f (n : Nat) (v : Fin n) : Nat := v.val

#eval show MetaM Unit from do
  let ctx ← Simp.mkContext {}
  let (_, _) ← Simp.SimpM.run ctx {} {} do
    for fn in [mkConst ``f, mkConst ``Nat.add, mkConst ``f] do
      match ← Simp.mkCongrSimp? fn with
      | none => IO.println s!"{← ppExpr fn}: none"
      | some thm => IO.println s!"{← ppExpr fn}: {← ppExpr thm.type} kinds={thm.argKinds.size}"
    IO.println s!"cache size: {(← get).congrCache.size}"
  pure ()
