-- spec 043 FR2: a proof edit that adds a linter warning to the edited theorem splices, and
-- the lint log in the `.olean` is a run without the snapshot's (spec 043 OQ3).

theorem t1 (n : Nat) : n + 0 = n := by
  simp

theorem t2 (n : Nat) (unused : n = n) : n = n := rfl
-- incr-edits: next version (spliced)
-- spec 043 FR2: a proof edit that adds a linter warning to the edited theorem splices, and
-- the lint log in the `.olean` is a run without the snapshot's (spec 043 OQ3).

theorem t1 (n : Nat) : n + 0 = n := by
  have h : n = n := rfl
  simp

theorem t2 (n : Nat) (unused : n = n) : n = n := rfl
-- incr-edits: next version (spliced)
-- spec 043 FR2: a proof edit that adds a linter warning to the edited theorem splices, and
-- the lint log in the `.olean` is a run without the snapshot's (spec 043 OQ3).

theorem t1 (n : Nat) : n + 0 = n := by
  simp

theorem t2 (n : Nat) (unused : n = n) : n = n := rfl
