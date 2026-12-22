-- spec 043 FR3: a proof edit whose tactic adds an auxiliary lemma (`omega`'s `t1._proof_1_1`)
-- declines: the later commands are given back only when the edited commands add the same
-- declarations.

theorem t1 (a b : Nat) (h : a < b) : a + 1 ≤ b := by
  exact h

theorem t2 (a b : Nat) (h : a ≤ b) : a ≤ b + 1 := by
  omega
-- incr-edits: next version (declined)
-- spec 043 FR3: a proof edit whose tactic adds an auxiliary lemma (`omega`'s `t1._proof_1_1`)
-- declines: the later commands are given back only when the edited commands add the same
-- declarations.

theorem t1 (a b : Nat) (h : a < b) : a + 1 ≤ b := by
  omega

theorem t2 (a b : Nat) (h : a ≤ b) : a ≤ b + 1 := by
  omega
-- incr-edits: next version (declined)
-- spec 043 FR3: a proof edit whose tactic adds an auxiliary lemma (`omega`'s `t1._proof_1_1`)
-- declines: the later commands are given back only when the edited commands add the same
-- declarations.

theorem t1 (a b : Nat) (h : a < b) : a + 1 ≤ b := by
  exact h

theorem t2 (a b : Nat) (h : a ≤ b) : a ≤ b + 1 := by
  omega
