-- spec 043 FR12: a proof edited on its own line, its length changed: the later commands read
-- nothing it changed, so the server takes them from the version before, every position in their
-- syntax and info trees moved by the edit's bytes; their hovers are a fresh server's.
def g (n : Nat) : Nat := n + 1

theorem t1 : g 1 = 2 := by decide

theorem t2 (n : Nat) : g n = n + 1 := rfl

example : g 3 = 4 := by decide

def h (n : Nat) : Nat := g (g n)

theorem t3 (n : Nat) : h n = n + 2 := by simp [h, g]

/-- A documented later declaration. -/
theorem t4 (a b : Nat) (hab : a = b) : b = a := by
  rw [hab]
-- lsp-edits: next version
-- spec 043 FR12: a proof edited on its own line, its length changed: the later commands read
-- nothing it changed, so the server takes them from the version before, every position in their
-- syntax and info trees moved by the edit's bytes; their hovers are a fresh server's.
def g (n : Nat) : Nat := n + 1

theorem t1 : g 1 = 2 := by  decide

theorem t2 (n : Nat) : g n = n + 1 := rfl

example : g 3 = 4 := by decide

def h (n : Nat) : Nat := g (g n)

theorem t3 (n : Nat) : h n = n + 2 := by simp [h, g]

/-- A documented later declaration. -/
theorem t4 (a b : Nat) (hab : a = b) : b = a := by
  rw [hab]
-- lsp-edits: next version, answered fast
-- spec 043 FR12: a proof edited on its own line, its length changed: the later commands read
-- nothing it changed, so the server takes them from the version before, every position in their
-- syntax and info trees moved by the edit's bytes; their hovers are a fresh server's.
def g (n : Nat) : Nat := n + 1

theorem t1 : g 1 = 2 := by (decide)

theorem t2 (n : Nat) : g n = n + 1 := rfl

example : g 3 = 4 := by decide

def h (n : Nat) : Nat := g (g n)

theorem t3 (n : Nat) : h n = n + 2 := by simp [h, g]

/-- A documented later declaration. -/
theorem t4 (a b : Nat) (hab : a = b) : b = a := by
  rw [hab]
-- lsp-edits: next version, answered fast
-- spec 043 FR12: a proof edited on its own line, its length changed: the later commands read
-- nothing it changed, so the server takes them from the version before, every position in their
-- syntax and info trees moved by the edit's bytes; their hovers are a fresh server's.
def g (n : Nat) : Nat := n + 1

theorem t1 : g 1 = 2 := by decide

theorem t2 (n : Nat) : g n = n + 1 := rfl

example : g 3 = 4 := by decide

def h (n : Nat) : Nat := g (g n)

theorem t3 (n : Nat) : h n = n + 2 := by simp [h, g]

/-- A documented later declaration. -/
theorem t4 (a b : Nat) (hab : a = b) : b = a := by
  rw [hab]
-- lsp-edits: next version
-- spec 043 FR12: a proof edited on its own line, its length changed: the later commands read
-- nothing it changed, so the server takes them from the version before, every position in their
-- syntax and info trees moved by the edit's bytes; their hovers are a fresh server's.
def g (n : Nat) : Nat := n + 1

theorem t1 : g 1 = 2 := by
  decide

theorem t2 (n : Nat) : g n = n + 1 := rfl

example : g 3 = 4 := by decide

def h (n : Nat) : Nat := g (g n)

theorem t3 (n : Nat) : h n = n + 2 := by simp [h, g]

/-- A documented later declaration. -/
theorem t4 (a b : Nat) (hab : a = b) : b = a := by
  rw [hab]
-- lsp-edits: next version
-- spec 043 FR12: a proof edited on its own line, its length changed: the later commands read
-- nothing it changed, so the server takes them from the version before, every position in their
-- syntax and info trees moved by the edit's bytes; their hovers are a fresh server's.
def g (n : Nat) : Nat := n + 1

theorem t1 : g 1 = 2 := by (decide)

theorem t2 (n : Nat) : g n = n + 1 := rfl

example : g 3 = 4 := by decide

def h (n : Nat) : Nat := g (g n)

theorem t3 (n : Nat) : h n = n + 2 := by simp [h, g]

/-- A documented later declaration. -/
theorem t4 (a b : Nat) (hab : a = b) : b = a := by
  rw [hab]
