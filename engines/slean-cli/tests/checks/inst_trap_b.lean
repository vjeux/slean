import Lean
class K (α : Type) where k : α
instance f : K Nat := ⟨8⟩
abbrev addB (a b : Bool) := or a b
theorem bad0 : f.k = 3 := by simp [f]
theorem bad1 : (addB true true) = false := by decide
theorem bad2 : (addB true true) = false := rfl
