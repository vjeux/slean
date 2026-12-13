-- spec 030 FR22: typing in one proof, each version answered from the deferred tail with the later
-- messages moved; then an edit after the tail's start checks the file in full.
theorem a (n : Nat) : n + 0 = n := by
  simp

theorem b (n : Nat) : 0 + n = n := by
  simp

theorem c : 2 + 2 = 4 := by
  decide

#check b

example : 1 = 1 := by
  sorry
-- daemon-check: next version
-- spec 030 FR22: typing in one proof, each version answered from the deferred tail with the later
-- messages moved; then an edit after the tail's start checks the file in full.
theorem a (n : Nat) : n + 0 = n := by
  skip
  simp

theorem b (n : Nat) : 0 + n = n := by
  simp

theorem c : 2 + 2 = 4 := by
  decide

#check b

example : 1 = 1 := by
  sorry
-- daemon-check: next version
-- spec 030 FR22: typing in one proof, each version answered from the deferred tail with the later
-- messages moved; then an edit after the tail's start checks the file in full.
theorem a (n : Nat) : n + 0 = n := by
  skip
  skip
  simp

theorem b (n : Nat) : 0 + n = n := by
  simp

theorem c : 2 + 2 = 4 := by
  decide

#check b

example : 1 = 1 := by
  sorry
-- daemon-check: next version
-- spec 030 FR22: typing in one proof, each version answered from the deferred tail with the later
-- messages moved; then an edit after the tail's start checks the file in full.
theorem a (n : Nat) : n + 0 = n := by
  simp only [Nat.add_zero]

theorem b (n : Nat) : 0 + n = n := by
  simp

theorem c : 2 + 2 = 4 := by
  decide

#check b

example : 1 = 1 := by
  sorry
-- daemon-check: next version
-- spec 030 FR22: typing in one proof, each version answered from the deferred tail with the later
-- messages moved; then an edit after the tail's start checks the file in full.
theorem a (n : Nat) : n + 0 = n := by
  simp only [Nat.add_zero]

theorem b (n : Nat) : 0 + n = n := by
  simp

theorem c : 2 + 2 = 4 := by
  rfl

#check b

example : 1 = 1 := by
  sorry
-- daemon-check: next version
-- spec 030 FR22: typing in one proof, each version answered from the deferred tail with the later
-- messages moved; then an edit after the tail's start checks the file in full.
theorem a (n : Nat) : n + 0 = n := by
  exact Nat.add_zero n

theorem b (n : Nat) : 0 + n = n := by
  simp

theorem c : 2 + 2 = 4 := by
  rfl

#check b

example : 1 = 1 := by
  sorry
-- daemon-check: next version
-- spec 030 FR22: typing in one proof, each version answered from the deferred tail with the later
-- messages moved; then an edit after the tail's start checks the file in full.
theorem a (n : Nat) : n + 0 = n := by
  exact Nat.add_zero n

theorem b (n : Nat) : 0 + n = n := by
  skip
  simp

theorem c : 2 + 2 = 4 := by
  rfl

#check b

example : 1 = 1 := by
  sorry
