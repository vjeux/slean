-- spec 043 FR3: a proof edit that uses a lemma of a module the file had not used yet
-- (`extraModUses`) splices, the module listed where a run without the snapshot lists it.

theorem t1 (a b : Nat) (h : a < b) : a + 1 ≤ b := by
  exact h

theorem t2 (a b : Nat) (h : a ≤ b) : a ≤ b + 1 := by
  exact Nat.le_succ_of_le h
-- incr-edits: next version (spliced)
-- spec 043 FR3: a proof edit that uses a lemma of a module the file had not used yet
-- (`extraModUses`) splices, the module listed where a run without the snapshot lists it.

theorem t1 (a b : Nat) (h : a < b) : a + 1 ≤ b := by
  exact Nat.succ_le_of_lt h

theorem t2 (a b : Nat) (h : a ≤ b) : a ≤ b + 1 := by
  exact Nat.le_succ_of_le h
-- incr-edits: next version (spliced)
-- spec 043 FR3: a proof edit that uses a lemma of a module the file had not used yet
-- (`extraModUses`) splices, the module listed where a run without the snapshot lists it.

theorem t1 (a b : Nat) (h : a < b) : a + 1 ≤ b := by
  exact h

theorem t2 (a b : Nat) (h : a ≤ b) : a ≤ b + 1 := by
  exact Nat.le_succ_of_le h
