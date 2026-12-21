-- spec 043 FR12: a later command with a linter message (a deprecation) does not keep the
-- language server from splicing an edit that moves bytes or lines: only a batch run writing an
-- `.olean` records lints, and the language server's spliced syntax is moved.
def g (n : Nat) : Nat := n + 1

@[deprecated g (since := "2024-01-01")] def oldG (n : Nat) : Nat := n + 1

theorem t1 : g 1 = 2 := by decide

theorem uses_old : oldG 2 = 3 := rfl

theorem t2 (n : Nat) : g n = n + 1 := rfl

example : g 3 = 4 := by decide
-- lsp-edits: next version
-- spec 043 FR12: a later command with a linter message (a deprecation) does not keep the
-- language server from splicing an edit that moves bytes or lines: only a batch run writing an
-- `.olean` records lints, and the language server's spliced syntax is moved.
def g (n : Nat) : Nat := n + 1

@[deprecated g (since := "2024-01-01")] def oldG (n : Nat) : Nat := n + 1

theorem t1 : g 1 = 2 := by  decide

theorem uses_old : oldG 2 = 3 := rfl

theorem t2 (n : Nat) : g n = n + 1 := rfl

example : g 3 = 4 := by decide
-- lsp-edits: next version, answered fast, spliced
-- spec 043 FR12: a later command with a linter message (a deprecation) does not keep the
-- language server from splicing an edit that moves bytes or lines: only a batch run writing an
-- `.olean` records lints, and the language server's spliced syntax is moved.
def g (n : Nat) : Nat := n + 1

@[deprecated g (since := "2024-01-01")] def oldG (n : Nat) : Nat := n + 1

theorem t1 : g 1 = 2 := by (decide)

theorem uses_old : oldG 2 = 3 := rfl

theorem t2 (n : Nat) : g n = n + 1 := rfl

example : g 3 = 4 := by decide
-- lsp-edits: next version, answered fast, spliced
-- spec 043 FR12: a later command with a linter message (a deprecation) does not keep the
-- language server from splicing an edit that moves bytes or lines: only a batch run writing an
-- `.olean` records lints, and the language server's spliced syntax is moved.
def g (n : Nat) : Nat := n + 1

@[deprecated g (since := "2024-01-01")] def oldG (n : Nat) : Nat := n + 1

theorem t1 : g 1 = 2 := by
  decide

theorem uses_old : oldG 2 = 3 := rfl

theorem t2 (n : Nat) : g n = n + 1 := rfl

example : g 3 = 4 := by decide
