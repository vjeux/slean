import Lean
private theorem Lean.Name.isPrefixOf.eq_1 : 1 = 1 := rfl
private axiom Lean.Name.isPrefixOf.eq_def : False
private def List.lookup.eq_1 : Nat := 0
theorem u (p : Lean.Name) : p.isPrefixOf p = true := by cases p <;> simp [Lean.Name.isPrefixOf]
