-- spec 043 FR2: a later command's linter warning, whose lint log entry takes its position from
-- the loaded syntax, declines an edit that moves the later text; an edit that keeps it splices.

theorem t1 (n : Nat) : n + 0 = n := by
  simp -- a

theorem later (n : Nat) (unused : n = n) : n = n := rfl
-- incr-edits: next version (declined)
-- spec 043 FR2: a later command's linter warning, whose lint log entry takes its position from
-- the loaded syntax, declines an edit that moves the later text; an edit that keeps it splices.

theorem t1 (n : Nat) : n + 0 = n := by
  skip
  simp -- a

theorem later (n : Nat) (unused : n = n) : n = n := rfl
-- incr-edits: next version (spliced)
-- spec 043 FR2: a later command's linter warning, whose lint log entry takes its position from
-- the loaded syntax, declines an edit that moves the later text; an edit that keeps it splices.

theorem t1 (n : Nat) : n + 0 = n := by
  skip
  simp -- b

theorem later (n : Nat) (unused : n = n) : n = n := rfl
