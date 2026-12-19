-- spec 043 FR3: a command that read a file through I/O (`include_str`, here the file itself)
-- gives no command of the snapshot back: the file may have changed since, as an `input_file`
-- Lake rebuilds the module for does with the text unchanged.

theorem t1 (n : Nat) : n + 0 = n := by
  simp

def me : String := include_str "Scenario.lean"

theorem t2 : me.length > 0 := by decide
-- incr-edits: next version (declined)
-- spec 043 FR3: a command that read a file through I/O (`include_str`, here the file itself)
-- gives no command of the snapshot back: the file may have changed since, as an `input_file`
-- Lake rebuilds the module for does with the text unchanged.

theorem t1 (n : Nat) : n + 0 = n := by
  simp only [Nat.add_zero]

def me : String := include_str "Scenario.lean"

theorem t2 : me.length > 0 := by decide
