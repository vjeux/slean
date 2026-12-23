import Lean
inductive C | r | g | b
def f (c : C) (n : Nat) : Nat := match c, n with | .r, 0 => 1 | .g, _ => 2 | _, m+1 => m | _, _ => 9
theorem t0 : f .r 0 = 1 := by simp [f]
theorem t1 (n) : f .g n = 2 := by simp [f]
theorem t2 : f .b 0 = 9 := by unfold f; rfl
theorem t3 (c n) : f c n = f c n := by unfold f; split <;> rfl
theorem t4 : f .r 0 = 1 := by delta f; rfl
