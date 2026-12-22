-- spec 031 FR99, spec 043 FR12: rapid edit/undo sequence (v1 -> v2 -> v3 == v1 -> v4 line add ->
-- v5 line remove -> v6) exercising pointer-identity ARMED matching (LSP-2c), syntax-keyed STASH
-- matching (LSP-3), and monotonic Kept.version (LSP-1/LSP-4) under both normal and `--rapid` runs.
def base (n : Nat) : Nat := n + 1

theorem t1 : base 1 = 2 := by decide

theorem t2 (n : Nat) : base n = n + 1 := rfl

theorem t3 (a b c : Nat) (h1 : a + 0 ≤ b) (h2 : b ≤ c) : a ≤ c := by omega

def helper (n : Nat) : Nat := base (base n)

theorem t4 (n : Nat) : helper n = n + 2 := by simp [helper, base]
-- lsp-edits: next version
-- spec 031 FR99, spec 043 FR12: rapid edit/undo sequence (v1 -> v2 -> v3 == v1 -> v4 line add ->
-- v5 line remove -> v6) exercising pointer-identity ARMED matching (LSP-2c), syntax-keyed STASH
-- matching (LSP-3), and monotonic Kept.version (LSP-1/LSP-4) under both normal and `--rapid` runs.
def base (n : Nat) : Nat := n + 1

theorem t1 : base 1 = 2 := by
  decide

theorem t2 (n : Nat) : base n = n + 1 := rfl

theorem t3 (a b c : Nat) (h1 : a + 0 ≤ b) (h2 : b ≤ c) : a ≤ c := by omega

def helper (n : Nat) : Nat := base (base n)

theorem t4 (n : Nat) : helper n = n + 2 := by simp [helper, base]
-- lsp-edits: next version, answered fast
-- spec 031 FR99, spec 043 FR12: rapid edit/undo sequence (v1 -> v2 -> v3 == v1 -> v4 line add ->
-- v5 line remove -> v6) exercising pointer-identity ARMED matching (LSP-2c), syntax-keyed STASH
-- matching (LSP-3), and monotonic Kept.version (LSP-1/LSP-4) under both normal and `--rapid` runs.
def base (n : Nat) : Nat := n + 1

theorem t1 : base 1 = 2 := by
  rfl

theorem t2 (n : Nat) : base n = n + 1 := rfl

theorem t3 (a b c : Nat) (h1 : a + 0 ≤ b) (h2 : b ≤ c) : a ≤ c := by omega

def helper (n : Nat) : Nat := base (base n)

theorem t4 (n : Nat) : helper n = n + 2 := by simp [helper, base]
-- lsp-edits: next version, answered fast
-- spec 031 FR99, spec 043 FR12: rapid edit/undo sequence (v1 -> v2 -> v3 == v1 -> v4 line add ->
-- v5 line remove -> v6) exercising pointer-identity ARMED matching (LSP-2c), syntax-keyed STASH
-- matching (LSP-3), and monotonic Kept.version (LSP-1/LSP-4) under both normal and `--rapid` runs.
def base (n : Nat) : Nat := n + 1

theorem t1 : base 1 = 2 := by
  decide

theorem t2 (n : Nat) : base n = n + 1 := rfl

theorem t3 (a b c : Nat) (h1 : a + 0 ≤ b) (h2 : b ≤ c) : a ≤ c := by omega

def helper (n : Nat) : Nat := base (base n)

theorem t4 (n : Nat) : helper n = n + 2 := by simp [helper, base]
-- lsp-edits: next version, answered fast
-- spec 031 FR99, spec 043 FR12: rapid edit/undo sequence (v1 -> v2 -> v3 == v1 -> v4 line add ->
-- v5 line remove -> v6) exercising pointer-identity ARMED matching (LSP-2c), syntax-keyed STASH
-- matching (LSP-3), and monotonic Kept.version (LSP-1/LSP-4) under both normal and `--rapid` runs.
def base (n : Nat) : Nat := n + 1

theorem t1 : base 1 = 2 := by
  have h : 1 + 1 = 2 := rfl
  exact h

theorem t2 (n : Nat) : base n = n + 1 := rfl

theorem t3 (a b c : Nat) (h1 : a + 0 ≤ b) (h2 : b ≤ c) : a ≤ c := by omega

def helper (n : Nat) : Nat := base (base n)

theorem t4 (n : Nat) : helper n = n + 2 := by simp [helper, base]
-- lsp-edits: next version, answered fast
-- spec 031 FR99, spec 043 FR12: rapid edit/undo sequence (v1 -> v2 -> v3 == v1 -> v4 line add ->
-- v5 line remove -> v6) exercising pointer-identity ARMED matching (LSP-2c), syntax-keyed STASH
-- matching (LSP-3), and monotonic Kept.version (LSP-1/LSP-4) under both normal and `--rapid` runs.
def base (n : Nat) : Nat := n + 1

theorem t1 : base 1 = 2 := by decide

theorem t2 (n : Nat) : base n = n + 1 := rfl

theorem t3 (a b c : Nat) (h1 : a + 0 ≤ b) (h2 : b ≤ c) : a ≤ c := by omega

def helper (n : Nat) : Nat := base (base n)

theorem t4 (n : Nat) : helper n = n + 2 := by simp [helper, base]
