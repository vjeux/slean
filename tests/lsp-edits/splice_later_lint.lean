-- spec 043 FR12: a later command with a linter message (no docstring) does not keep the
-- language server from splicing an edit that moves bytes or lines: only a batch run writing an
-- `.olean` records lints, and the language server's spliced syntax is moved. A deprecation's
-- message holds a suggestion with its place, so once lines have moved the splice ends there (FR24).
def g (n : Nat) : Nat := n + 1

@[deprecated g (since := "2024-01-01")] def oldG (n : Nat) : Nat := n + 1

theorem t1 : g 1 = 2 := by decide

set_option linter.missingDocs true in
def undocumented : Nat := g 5

theorem uses_old : oldG 2 = 3 := rfl

theorem t2 (n : Nat) : g n = n + 1 := rfl

example : g 3 = 4 := by decide

theorem t3 (n : Nat) : g n + 1 = n + 2 := rfl

theorem t4 (n : Nat) : g (g n) = n + 2 := rfl

example : g (g 3) = 5 := by decide
-- lsp-edits: next version
-- spec 043 FR12: a later command with a linter message (no docstring) does not keep the
-- language server from splicing an edit that moves bytes or lines: only a batch run writing an
-- `.olean` records lints, and the language server's spliced syntax is moved. A deprecation's
-- message holds a suggestion with its place, so once lines have moved the splice ends there (FR24).
def g (n : Nat) : Nat := n + 1

@[deprecated g (since := "2024-01-01")] def oldG (n : Nat) : Nat := n + 1

theorem t1 : g 1 = 2 := by  decide

set_option linter.missingDocs true in
def undocumented : Nat := g 5

theorem uses_old : oldG 2 = 3 := rfl

theorem t2 (n : Nat) : g n = n + 1 := rfl

example : g 3 = 4 := by decide

theorem t3 (n : Nat) : g n + 1 = n + 2 := rfl

theorem t4 (n : Nat) : g (g n) = n + 2 := rfl

example : g (g 3) = 5 := by decide
-- lsp-edits: next version, answered fast, spliced
-- spec 043 FR12: a later command with a linter message (no docstring) does not keep the
-- language server from splicing an edit that moves bytes or lines: only a batch run writing an
-- `.olean` records lints, and the language server's spliced syntax is moved. A deprecation's
-- message holds a suggestion with its place, so once lines have moved the splice ends there (FR24).
def g (n : Nat) : Nat := n + 1

@[deprecated g (since := "2024-01-01")] def oldG (n : Nat) : Nat := n + 1

theorem t1 : g 1 = 2 := by (decide)

set_option linter.missingDocs true in
def undocumented : Nat := g 5

theorem uses_old : oldG 2 = 3 := rfl

theorem t2 (n : Nat) : g n = n + 1 := rfl

example : g 3 = 4 := by decide

theorem t3 (n : Nat) : g n + 1 = n + 2 := rfl

theorem t4 (n : Nat) : g (g n) = n + 2 := rfl

example : g (g 3) = 5 := by decide
-- lsp-edits: next version, answered fast, spliced 1
-- spec 043 FR12: a later command with a linter message (no docstring) does not keep the
-- language server from splicing an edit that moves bytes or lines: only a batch run writing an
-- `.olean` records lints, and the language server's spliced syntax is moved. A deprecation's
-- message holds a suggestion with its place, so once lines have moved the splice ends there (FR24).
def g (n : Nat) : Nat := n + 1

@[deprecated g (since := "2024-01-01")] def oldG (n : Nat) : Nat := n + 1

theorem t1 : g 1 = 2 := by
  decide

set_option linter.missingDocs true in
def undocumented : Nat := g 5

theorem uses_old : oldG 2 = 3 := rfl

theorem t2 (n : Nat) : g n = n + 1 := rfl

example : g 3 = 4 := by decide

theorem t3 (n : Nat) : g n + 1 = n + 2 := rfl

theorem t4 (n : Nat) : g (g n) = n + 2 := rfl

example : g (g 3) = 5 := by decide
