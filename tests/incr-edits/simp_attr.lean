-- spec 043 FR6: adding `@[simp]` declines (a later `simp` may use it).

theorem two_eq (n : Nat) : n + n = 2 * n := by
  omega

theorem later (n : Nat) : n + n + 0 = 2 * n := by
  simp only [Nat.add_zero]
  omega
-- incr-edits: next version (declined)
-- spec 043 FR6: adding `@[simp]` declines (a later `simp` may use it).

@[simp] theorem two_eq (n : Nat) : n + n = 2 * n := by
  omega

theorem later (n : Nat) : n + n + 0 = 2 * n := by
  simp only [Nat.add_zero]
  omega
