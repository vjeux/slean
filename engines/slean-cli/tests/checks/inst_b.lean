import Lean
class K (α : Type) where k : α
instance f : K Nat := ⟨8⟩
abbrev addB (a b : Bool) := or a b
theorem t0 : f.k = 8 := by simp [f]
theorem t1 : (K.k : Nat) = 8 := by unfold f; rfl
theorem t2 : (addB true true) = true := by decide
theorem t3 : (addB true true) = true := rfl
