import Lean
def f (n : Nat) : Nat := if h : n = 0 then 7 else f (n - 1) * 2
termination_by n
decreasing_by omega
theorem bad0 : f 0 = 1 := by simp [f]
theorem bad1 : f 0 = 1 := by rw [f]; rfl
theorem bad2 (n) : f n = if h : n = 0 then 1 else f (n / 2) + 1 := f.eq_1 n
theorem bad3 : f 0 = 1 := by unfold f; simp
