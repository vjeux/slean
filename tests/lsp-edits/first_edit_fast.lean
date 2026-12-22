-- spec 031 FR99, spec 043 FR12: the file's first change is answered fast and spliced (the version
-- the worker opened with was recorded and kept), and so is a later change above the first one's
-- commands (they were recorded at the opening, not re-elaborated since).
def g (n : Nat) : Nat := n + 1

theorem t1 : g 1 = 2 := by decide

theorem t2 : g 2 = 3 := by decide

theorem t3 (n : Nat) : g n = n + 1 := rfl

example : g 3 = 4 := by decide
-- lsp-edits: next version, answered fast, spliced
-- spec 031 FR99, spec 043 FR12: the file's first change is answered fast and spliced (the version
-- the worker opened with was recorded and kept), and so is a later change above the first one's
-- commands (they were recorded at the opening, not re-elaborated since).
def g (n : Nat) : Nat := n + 1

theorem t1 : g 1 = 2 := by decide

theorem t2 : g 2 = 3 := by (decide)

theorem t3 (n : Nat) : g n = n + 1 := rfl

example : g 3 = 4 := by decide
-- lsp-edits: next version, answered fast, spliced
-- spec 031 FR99, spec 043 FR12: the file's first change is answered fast and spliced (the version
-- the worker opened with was recorded and kept), and so is a later change above the first one's
-- commands (they were recorded at the opening, not re-elaborated since).
def g (n : Nat) : Nat := n + 1

theorem t1 : g 1 = 2 := by (decide)

theorem t2 : g 2 = 3 := by (decide)

theorem t3 (n : Nat) : g n = n + 1 := rfl

example : g 3 = 4 := by decide
