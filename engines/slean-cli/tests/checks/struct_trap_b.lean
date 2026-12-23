import Lean
def f : Nat → Nat | 0 => 5 | n+1 => f n * 3
theorem bad0 : f 0 = 1 := by simp [f]
theorem bad1 (n) : f (n+1) = f n + 2 := by rw [f]
theorem bad2 (n) : f (n+1) = f n + 2 := f.eq_2 n
theorem bad3 : f 0 = 1 := by unfold f; rfl
theorem bad4 : f 0 = 1 := f.eq_1
