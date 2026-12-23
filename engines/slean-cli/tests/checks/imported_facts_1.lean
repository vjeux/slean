import Lean
open Lean
theorem a1 (p : Name) : p.isPrefixOf p = true := by cases p <;> simp [Name.isPrefixOf]
theorem a2 (a : Nat) : List.lookup a ([] : List (Nat × Nat)) = none := by simp [List.lookup]
theorem a3 (a : Nat) (b : Nat) : List.lookup a [(a, b)] = some b := by simp [List.lookup]
theorem a4 (f : Nat → Nat) (a : Nat) : Nat.repeat f 0 a = a := by unfold Nat.repeat; rfl
theorem a5 (e : Expr) (h : e = .bvar 0) : e.getAppFn = e := by subst h; rw [Expr.getAppFn] <;> simp
