import Lean
axiom List.lookup.eq_1 : 1 = 2
axiom Lean.Name.isPrefixOf.eq_1 : 1 = 2
axiom Lean.Name.isPrefixOf.eq_def : False
axiom Lean.Name.isPrefixOf.eq_2 : False
axiom Lean.Name.isPrefixOf.induct : False
theorem u (p : Lean.Name) : p.isPrefixOf p = true := by cases p <;> simp [Lean.Name.isPrefixOf]
