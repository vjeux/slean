-- spec 043 FR3: a later `sorry`'s name holds its position, so an edit that moves its line
-- declines; one that keeps the lines splices.

theorem t1 (n : Nat) : n + 0 = n := by
  simp

theorem later (n : Nat) : n * 1 = n := by
  sorry
-- incr-edits: next version (declined)
-- spec 043 FR3: a later `sorry`'s name holds its position, so an edit that moves its line
-- declines; one that keeps the lines splices.

theorem t1 (n : Nat) : n + 0 = n := by
  skip
  simp

theorem later (n : Nat) : n * 1 = n := by
  sorry
-- incr-edits: next version (spliced)
-- spec 043 FR3: a later `sorry`'s name holds its position, so an edit that moves its line
-- declines; one that keeps the lines splices.

theorem t1 (n : Nat) : n + 0 = n := by
  skip
  simp only [Nat.add_zero]

theorem later (n : Nat) : n * 1 = n := by
  sorry
