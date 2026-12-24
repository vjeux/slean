-- spec 043 FR12: the second version has another letter before `b` that's no command's, and the fourth another command behind
-- `a`, which isn't finished. Lean gives `b` and `a` back all the same, with what its parser said of what was there. Each time
-- the next version's edit is above them: they're elaborated again, and say what is there now.
theorem edited : 1 + 1 = 2 := by rfl
) def b := 1
theorem goal (n : Nat) : n + 0 = n := by
  exact rfl
def a : Nat :=
theorem c : 1 = 1 := rfl
def last := 1
-- lsp-edits: after the same edits
-- lsp-edits: next version
-- spec 043 FR12: the second version has another letter before `b` that's no command's, and the fourth another command behind
-- `a`, which isn't finished. Lean gives `b` and `a` back all the same, with what its parser said of what was there. Each time
-- the next version's edit is above them: they're elaborated again, and say what is there now.
theorem edited : 1 + 1 = 2 := by rfl
] def b := 1
theorem goal (n : Nat) : n + 0 = n := by
  exact rfl
def a : Nat :=
theorem c : 1 = 1 := rfl
def last := 1
-- lsp-edits: after the same edits
-- lsp-edits: next version
-- spec 043 FR12: the second version has another letter before `b` that's no command's, and the fourth another command behind
-- `a`, which isn't finished. Lean gives `b` and `a` back all the same, with what its parser said of what was there. Each time
-- the next version's edit is above them: they're elaborated again, and say what is there now.
theorem edited : 1 + 1 = 2 := by exact (rfl : 2 = 2)
] def b := 1
theorem goal (n : Nat) : n + 0 = n := by
  exact rfl
def a : Nat :=
theorem c : 1 = 1 := rfl
def last := 1
-- lsp-edits: after the same edits
-- lsp-edits: next version
-- spec 043 FR12: the second version has another letter before `b` that's no command's, and the fourth another command behind
-- `a`, which isn't finished. Lean gives `b` and `a` back all the same, with what its parser said of what was there. Each time
-- the next version's edit is above them: they're elaborated again, and say what is there now.
theorem edited : 1 + 1 = 2 := by exact (rfl : 2 = 2)
] def b := 1
theorem goal (n : Nat) : n + 0 = n := by
  exact rfl
def a : Nat :=
example : 1 = 1 := rfl
def last := 1
-- lsp-edits: after the same edits
-- lsp-edits: next version
-- spec 043 FR12: the second version has another letter before `b` that's no command's, and the fourth another command behind
-- `a`, which isn't finished. Lean gives `b` and `a` back all the same, with what its parser said of what was there. Each time
-- the next version's edit is above them: they're elaborated again, and say what is there now.
theorem edited : 1 + 1 = 2 := by rfl
] def b := 1
theorem goal (n : Nat) : n + 0 = n := by
  exact rfl
def a : Nat :=
example : 1 = 1 := rfl
def last := 1
-- lsp-edits: after the same edits
