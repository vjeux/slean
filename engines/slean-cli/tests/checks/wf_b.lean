import Lean
def f (n : Nat) : Nat := if h : n = 0 then 7 else f (n - 1) * 2
termination_by n
decreasing_by omega
theorem t0 : f 0 = 7 := by simp [f]
theorem t1 : f 0 = 7 := by rw [f]; rfl
theorem t2 : f 0 = 7 := by unfold f; simp
theorem t3 (n) : f n = if h : n = 0 then 7 else f (n - 1) * 2 := f.eq_1 n
theorem t4 (n) : 0 < f n := by induction n using f.induct <;> unfold f <;> simp_all
