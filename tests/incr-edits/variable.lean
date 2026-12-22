-- spec 043 FR6: an edit to a `variable` declines (the later declarations' binders change).

variable (n : Nat)

theorem later : n + 0 = n := by
  simp
-- incr-edits: next version (declined)
-- spec 043 FR6: an edit to a `variable` declines (the later declarations' binders change).

variable {n : Nat}

theorem later : n + 0 = n := by
  simp
