-- spec 043 FR3: a command before the edit is given back whatever it did outside Lean (here it asks
-- whether a path is there), as stock Lean's `--incr-load` gives it, and so are the later ones that
-- read no change.
#eval System.FilePath.pathExists "."

theorem t1 (n : Nat) : n + 0 = n := by
  simp

theorem t2 (n : Nat) : 0 + n = n := by simp
-- incr-edits: next version (spliced)
-- spec 043 FR3: a command before the edit is given back whatever it did outside Lean (here it asks
-- whether a path is there), as stock Lean's `--incr-load` gives it, and so are the later ones that
-- read no change.
#eval System.FilePath.pathExists "."

theorem t1 (n : Nat) : n + 0 = n := by
  simp only [Nat.add_zero]

theorem t2 (n : Nat) : 0 + n = n := by simp
