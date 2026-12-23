import Lean
open Lean
theorem bad1 (p q r : Name) : p.isPrefixOf r = q.isPrefixOf r := by simp
theorem bad2 (a b : Nat) (l : List (Nat × Nat)) : l.lookup a = l.lookup b := by congr
theorem bad3 : 1 = 2 := by decide
theorem bad4 : (2 + 3 : Nat) = 6 := by decide
theorem bad5 (p : Name) : p.isPrefixOf p = false := by simp
theorem bad6 (a b : Nat) : List.lookup a [(a, b)] = none := by simp
theorem bad7 (a b : Nat) : List.lookup a [(a, b)] = none := by simp [List.lookup]
theorem bad8 : False := by grind [List.lookup, Name.isPrefixOf]
