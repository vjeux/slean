-- spec 043 FR1, FR3: a proof edit that adds, removes or lengthens lines splices the later
-- commands; their messages, declaration ranges, module documentation and `.ilean` references
-- move with it.

theorem t1 (n : Nat) : n + 0 = n := by
  simp

theorem t2 (a b : Nat) : a + b = b + a := by
  omega

/-! ## Later declarations

Module documentation after the edit: its range moves with it. -/

/-- A later declaration with a message of its own (`#check` below): it moves with the edit. -/
theorem t3 (n : Nat) (_h : n = n) : n = n := by
  exact rfl

theorem t4 (a b : Nat) : a + b = b + a := Nat.add_comm a b

example : t4 1 2 = t4 1 2 := rfl
#check t4
-- incr-edits: next version (spliced)
-- spec 043 FR1, FR3: a proof edit that adds, removes or lengthens lines splices the later
-- commands; their messages, declaration ranges, module documentation and `.ilean` references
-- move with it.

theorem t1 (n : Nat) : n + 0 = n := by
  skip
  simp

theorem t2 (a b : Nat) : a + b = b + a := by
  omega

/-! ## Later declarations

Module documentation after the edit: its range moves with it. -/

/-- A later declaration with a message of its own (`#check` below): it moves with the edit. -/
theorem t3 (n : Nat) (_h : n = n) : n = n := by
  exact rfl

theorem t4 (a b : Nat) : a + b = b + a := Nat.add_comm a b

example : t4 1 2 = t4 1 2 := rfl
#check t4
-- incr-edits: next version (spliced)
-- spec 043 FR1, FR3: a proof edit that adds, removes or lengthens lines splices the later
-- commands; their messages, declaration ranges, module documentation and `.ilean` references
-- move with it.

theorem t1 (n : Nat) : n + 0 = n := by
  simp

theorem t2 (a b : Nat) : a + b = b + a := by
  omega

/-! ## Later declarations

Module documentation after the edit: its range moves with it. -/

/-- A later declaration with a message of its own (`#check` below): it moves with the edit. -/
theorem t3 (n : Nat) (_h : n = n) : n = n := by
  exact rfl

theorem t4 (a b : Nat) : a + b = b + a := Nat.add_comm a b

example : t4 1 2 = t4 1 2 := rfl
#check t4
-- incr-edits: next version (spliced)
-- spec 043 FR1, FR3: a proof edit that adds, removes or lengthens lines splices the later
-- commands; their messages, declaration ranges, module documentation and `.ilean` references
-- move with it.

theorem t1 (n : Nat) : n + 0 = n := by
  simp only [Nat.add_zero]

theorem t2 (a b : Nat) : a + b = b + a := by
  omega

/-! ## Later declarations

Module documentation after the edit: its range moves with it. -/

/-- A later declaration with a message of its own (`#check` below): it moves with the edit. -/
theorem t3 (n : Nat) (_h : n = n) : n = n := by
  exact rfl

theorem t4 (a b : Nat) : a + b = b + a := Nat.add_comm a b

example : t4 1 2 = t4 1 2 := rfl
#check t4
-- incr-edits: next version (spliced)
-- spec 043 FR1, FR3: a proof edit that adds, removes or lengthens lines splices the later
-- commands; their messages, declaration ranges, module documentation and `.ilean` references
-- move with it.

theorem t1 (n : Nat) : n + 0 = n := by
  skip

  skip
  simp only [Nat.add_zero]

theorem t2 (a b : Nat) : a + b = b + a := by
  omega

/-! ## Later declarations

Module documentation after the edit: its range moves with it. -/

/-- A later declaration with a message of its own (`#check` below): it moves with the edit. -/
theorem t3 (n : Nat) (_h : n = n) : n = n := by
  exact rfl

theorem t4 (a b : Nat) : a + b = b + a := Nat.add_comm a b

example : t4 1 2 = t4 1 2 := rfl
#check t4
