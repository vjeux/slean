-- incr-edits: with -Dinternal.cmdlineSnapshots=false
-- spec 043 FR2: with full snapshots, which this option gives a run without a snapshot too, that one's `.ilean` has the
-- references of the elaborators' own info trees as well, of a tactic block's. A run that goes on from a snapshot has the
-- same, and those of the commands that it was given back stand where they are now. (They stood where they were.)

theorem first (n : Nat) : n + 0 = n := by
  -- a comment
  have h : n = n := rfl
  simp

/-- A later one: its places move with the edit, its declaration's too. -/
theorem second (a b : Nat) : a + b = b + a := by
  have h : b + a = a + b := Nat.add_comm b a
  exact h.symm

theorem third (a b : Nat) : a + b = b + a := second a b

example : third 1 2 = third 1 2 := rfl
#check third
-- incr-edits: next version (spliced)
-- incr-edits: with -Dinternal.cmdlineSnapshots=false
-- spec 043 FR2: with full snapshots, which this option gives a run without a snapshot too, that one's `.ilean` has the
-- references of the elaborators' own info trees as well, of a tactic block's. A run that goes on from a snapshot has the
-- same, and those of the commands that it was given back stand where they are now. (They stood where they were.)

theorem first (n : Nat) : n + 0 = n := by
  -- a comment
  -- two more lines
  -- of it
  have h : n = n := rfl
  simp

/-- A later one: its places move with the edit, its declaration's too. -/
theorem second (a b : Nat) : a + b = b + a := by
  have h : b + a = a + b := Nat.add_comm b a
  exact h.symm

theorem third (a b : Nat) : a + b = b + a := second a b

example : third 1 2 = third 1 2 := rfl
#check third
