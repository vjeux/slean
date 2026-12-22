import Lean
def f : Nat → Nat | 0 => 1 | n+1 => f n + 2
theorem t0 : f 0 = 1 := by simp [f]
theorem t1 (n) : f (n+1) = f n + 2 := by rw [f]
theorem t2 (n) : f (n+1) = f n + 2 := f.eq_2 n
theorem t3 : f 0 = 1 := by unfold f; rfl
theorem t4 (n) : 0 < f n := by induction n using f.induct <;> simp_all [f]
