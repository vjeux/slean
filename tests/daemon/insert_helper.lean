-- spec 030 FR18: a helper lemma inserted between two theorems, then removed; a proof edit that
-- adds a line moves the later messages.
theorem a : 1 + 1 = 2 := rfl

theorem b : 2 + 2 = 4 := by
  sorry

theorem c (n : Nat) : n + 0 = n := by simp

#check c
-- daemon-check: next version
-- spec 030 FR18: a helper lemma inserted between two theorems, then removed; a proof edit that
-- adds a line moves the later messages.
theorem a : 1 + 1 = 2 := rfl

theorem helper (n : Nat) : 0 + n = n := by simp

theorem b : 2 + 2 = 4 := by
  sorry

theorem c (n : Nat) : n + 0 = n := by simp

#check c
-- daemon-check: next version
-- spec 030 FR18: a helper lemma inserted between two theorems, then removed; a proof edit that
-- adds a line moves the later messages.
theorem a : 1 + 1 = 2 := by
  have h : 1 = 1 := rfl
  rfl

theorem b : 2 + 2 = 4 := by
  sorry

theorem c (n : Nat) : n + 0 = n := by simp

#check c
