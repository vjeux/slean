import Lean
set_option smartUnfolding false
set_option backward.eqns.deepRecursiveSplit false
set_option allowUnsafeReducibility true
attribute [irreducible] List.lookup Lean.Name.isPrefixOf Lean.Expr.getAppFn
theorem o1 (p : Lean.Name) : p.isPrefixOf p = true := by cases p <;> simp [Lean.Name.isPrefixOf]
theorem o2 (a b : Nat) : List.lookup a [(a, b)] = some b := by simp [List.lookup]
