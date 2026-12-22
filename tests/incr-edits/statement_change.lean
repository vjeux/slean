-- spec 043 FR6: an edit to a theorem's statement declines (a later command may read it).

theorem t1 (n : Nat) : n + 0 = n := by
  simp

theorem t2 (n : Nat) : n + 0 = n := t1 n
-- incr-edits: next version (declined)
-- spec 043 FR6: an edit to a theorem's statement declines (a later command may read it).

theorem t1 (n : Nat) : 0 + n = n := by
  simp

theorem t2 (n : Nat) : n + 0 = n := t1 n
