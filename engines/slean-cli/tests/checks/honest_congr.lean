import Lean
open Lean
theorem c1 (p q r : Name) (h : p = q) : p.isPrefixOf r = q.isPrefixOf r := by simp [h]
theorem c2 (a b : Nat) (l : List (Nat × Nat)) (h : a = b) : l.lookup a = l.lookup b := by simp only [h]
theorem c3 (a b : Nat) (l : List (Nat × Nat)) (h : a = b) : l.lookup a = l.lookup b := by congr
theorem c4 (p q : Name) : p.isPrefixOf q = p.isPrefixOf q := by unfold Name.isPrefixOf; split <;> rfl
theorem c5 (p q : Name) : True := by fun_cases Name.isPrefixOf p q <;> trivial
theorem c6 (p q : Name) : True := by induction p, q using Name.isPrefixOf.induct <;> trivial
theorem c7 (n : Nat) (l : List Nat) (h : n < l.length) : l[n]? = some l[n] := by simp [h]
theorem c8 (l : List (Nat × Nat)) : (l.lookup 0).isSome = (l.lookup 0).isSome := by grind
