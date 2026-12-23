import Lean
open Lean
theorem h1 (p : Name) : p.isPrefixOf p = true := by cases p <;> simp [Name.isPrefixOf]
theorem h2 (a : Nat) (b : Nat) : List.lookup a [(a, b)] = some b := by simp [List.lookup]
theorem h3 (f : Nat → Nat) (a : Nat) : Nat.repeat f 0 a = a := by unfold Nat.repeat; rfl
theorem h4 (p q : Name) (h : p = q) : p.isPrefixOf q = true := by subst h; cases p <;> simp [Name.isPrefixOf]
theorem h5 : (2 + 3 : Nat) = 5 := by decide
theorem h6 : ([] : List Nat).map (· + 1) = [] := by simp
theorem h7 (l : List Nat) : (l.map id).length = l.length := by simp
theorem h8 (l : List (Nat × Nat)) (h : l = []) : l.lookup 3 = none := by simp [h, List.lookup]
