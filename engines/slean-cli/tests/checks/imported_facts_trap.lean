import Lean
open Lean
theorem bad1 (p : Name) : p.isPrefixOf p = false := by cases p <;> simp [Name.isPrefixOf]
theorem bad2 (a : Nat) (b : Nat) : List.lookup a [(a, b)] = none := by simp [List.lookup]
theorem bad3 (f : Nat → Nat) (a : Nat) : Nat.repeat f 0 a = f a := by unfold Nat.repeat; rfl
theorem bad4 : False := by have := @Name.isPrefixOf.eq_1; simp_all
theorem bad5 : 1 = 2 := Name.isPrefixOf.eq_1
theorem bad6 : 1 = 2 := List.lookup.eq_1
theorem bad7 : False := by have := @List.lookup.eq_def; simp_all
