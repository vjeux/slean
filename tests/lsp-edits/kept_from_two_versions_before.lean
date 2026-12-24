-- spec 043 FR12: the first edit is at the end, so Lean gives the commands above it back as they are, with the text of the
-- version that they were parsed from. The second one, above them, moves them: the goals in the last letters of each are
-- there, and the information of a `variable`'s binder.
theorem edited : 1 + 1 = 2 := by rfl

theorem goal (n : Nat) : n + 0 = n := by
  exact rfl

variable (k : Nat) (h : k = 1)

theorem uses : 1 = k := by
  exact h.symm

example : k + 0 = k := rfl

def last := 1
-- lsp-edits: next version
-- spec 043 FR12: the first edit is at the end, so Lean gives the commands above it back as they are, with the text of the
-- version that they were parsed from. The second one, above them, moves them: the goals in the last letters of each are
-- there, and the information of a `variable`'s binder.
theorem edited : 1 + 1 = 2 := by rfl

theorem goal (n : Nat) : n + 0 = n := by
  exact rfl

variable (k : Nat) (h : k = 1)

theorem uses : 1 = k := by
  exact h.symm

example : k + 0 = k := rfl

def last := 2
-- lsp-edits: next version, spliced
-- spec 043 FR12: the first edit is at the end, so Lean gives the commands above it back as they are, with the text of the
-- version that they were parsed from. The second one, above them, moves them: the goals in the last letters of each are
-- there, and the information of a `variable`'s binder.
theorem edited : 1 + 1 = 2 := by exact (rfl : 2 = 2)

theorem goal (n : Nat) : n + 0 = n := by
  exact rfl

variable (k : Nat) (h : k = 1)

theorem uses : 1 = k := by
  exact h.symm

example : k + 0 = k := rfl

def last := 2
-- lsp-edits: next version, spliced
-- spec 043 FR12: the first edit is at the end, so Lean gives the commands above it back as they are, with the text of the
-- version that they were parsed from. The second one, above them, moves them: the goals in the last letters of each are
-- there, and the information of a `variable`'s binder.
theorem edited : 1 + 1 = 2 := by rfl

theorem goal (n : Nat) : n + 0 = n := by
  exact rfl

variable (k : Nat) (h : k = 1)

theorem uses : 1 = k := by
  exact h.symm

example : k + 0 = k := rfl

def last := 2
