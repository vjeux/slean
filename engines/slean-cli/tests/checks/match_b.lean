import Lean
inductive C | r | g | b
def f (c : C) (n : Nat) : Nat := match c, n with | .r, 0 => 4 | .g, 0 => 5 | .b, m+1 => m | _, _ => 6
theorem t0 : f .r 0 = 4 := by simp [f]
theorem t1 (n) : f .g (n+1) = 6 := by simp [f]
theorem t2 : f .b 0 = 6 := by unfold f; rfl
theorem t3 (c n) : f c n = f c n := by unfold f; split <;> rfl
theorem t4 : f .r 0 = 4 := by delta f; rfl
