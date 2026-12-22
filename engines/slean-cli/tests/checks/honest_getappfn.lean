import Lean
theorem g1 (e : Lean.Expr) : e.getAppFn = e.getAppFn := by unfold Lean.Expr.getAppFn; split <;> rfl
theorem g2 (a b : Nat) : List.lookup a [(a, b)] = some b := by simp [List.lookup]
theorem g3 (p : Lean.Name) : p.isPrefixOf p = true := by cases p <;> simp [Lean.Name.isPrefixOf]
theorem g4 (a : Nat) (l : List (Nat × Nat)) (b : Nat) : List.lookup a ((a, b) :: l) = some b := by rw [List.lookup]; simp
