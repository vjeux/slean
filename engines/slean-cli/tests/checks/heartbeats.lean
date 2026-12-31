import Lean
set_option maxHeartbeats 50 in
theorem t (a b c d : Nat) (h : a * b = c) (g : c ≤ d) : a * b ≤ d + 0 ∧ (a + b) * (c + d) = a * c + a * d + (b * c + b * d) := by
  constructor
  · omega
  · simp [Nat.add_mul, Nat.mul_add]
