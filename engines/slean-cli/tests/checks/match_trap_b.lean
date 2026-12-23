import Lean
inductive C | r | g | b
def f (c : C) (n : Nat) : Nat := match c, n with | .r, 0 => 4 | .g, 0 => 5 | .b, m+1 => m | _, _ => 6
theorem bad0 : f .r 0 = 1 := by simp [f]
theorem bad1 (n) : f .g n = 2 := by simp [f]
theorem bad2 : f .b 0 = 9 := by unfold f; rfl
