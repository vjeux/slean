import Lean
def f (n : Nat) : Nat := if h : n = 0 then 1 else f (n / 2) + 1
termination_by n
decreasing_by omega
theorem t0 : f 0 = 1 := by simp [f]
theorem t1 : f 0 = 1 := by rw [f]; rfl
theorem t2 : f 0 = 1 := by unfold f; simp
theorem t3 (n) : f n = if h : n = 0 then 1 else f (n / 2) + 1 := f.eq_1 n
theorem t4 (n) : 0 < f n := by induction n using f.induct <;> unfold f <;> simp_all
