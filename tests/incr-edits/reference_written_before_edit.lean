-- spec 043 FR19: a command before the edit that wrote a global reference is given back, and the process
-- that loads the snapshot never sees what it wrote: a later command, which may have read it, is
-- elaborated again, as stock Lean's is.
#eval IO.stdGenRef.set (mkStdGen 1)

theorem t1 (n : Nat) : n + 0 = n := by
  simp

theorem t2 (n : Nat) : 0 + n = n := by simp
-- incr-edits: next version (declined)
-- spec 043 FR19: a command before the edit that wrote a global reference is given back, and the process
-- that loads the snapshot never sees what it wrote: a later command, which may have read it, is
-- elaborated again, as stock Lean's is.
#eval IO.stdGenRef.set (mkStdGen 1)

theorem t1 (n : Nat) : n + 0 = n := by
  simp only [Nat.add_zero]

theorem t2 (n : Nat) : 0 + n = n := by simp
