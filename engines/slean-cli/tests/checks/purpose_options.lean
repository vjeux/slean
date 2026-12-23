import Lean
set_option smartUnfolding false
set_option simprocs false
set_option maxRecDepth 60 in
theorem o1 (p : Lean.Name) : p.isPrefixOf p = true := by cases p <;> simp [Lean.Name.isPrefixOf]
set_option debug.skipKernelTC true in
theorem o3 (a b : Nat) : List.lookup a [(a, b)] = some b := by simp [List.lookup]
set_option backward.eqns.nonrec false in
set_option backward.eqns.deepRecursiveSplit false in
theorem o4 (e : Lean.Expr) (h : e = .bvar 0) : e.getAppFn = e := by subst h; rw [Lean.Expr.getAppFn] <;> simp
set_option autoImplicit true
set_option linter.all true in
theorem o5 : x = x := rfl
open Lean Name in
theorem o6 (p : Name) : isPrefixOf p p = true := by cases p <;> simp [isPrefixOf]
