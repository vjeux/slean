import Lean
class K (α : Type) where k : α
instance f : K Nat := ⟨3⟩
abbrev addB (a b : Bool) := xor a b
theorem t0 : f.k = 3 := by simp [f]
theorem t1 : (K.k : Nat) = 3 := by unfold f; rfl
theorem t2 : (addB true true) = false := by decide
theorem t3 : (addB true true) = false := rfl
