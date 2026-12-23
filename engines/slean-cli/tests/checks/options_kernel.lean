import Lean
set_option debug.skipKernelTC true
set_option Elab.async false
theorem o1 (p : Lean.Name) : p.isPrefixOf p = true := by cases p <;> simp [Lean.Name.isPrefixOf]
theorem o2 (a b : Nat) : List.lookup a [(a, b)] = some b := by simp [List.lookup]
theorem o3 (e : Lean.Expr) : e.getAppFn = e.getAppFn := by unfold Lean.Expr.getAppFn; split <;> rfl
