-- spec 043 FR31, spec 031 FR99: the parser says nothing of what's no command where it still recovers from the command before.
-- An edit after which that parses, or doesn't, changes what's said of the letters below it.
theorem a : 1 + 1 = 2 := foo +
) def b : Nat := 1
theorem c : b = 1 := rfl
theorem last (n : Nat) : n + 0 = n := rfl
-- lsp-edits: next version
theorem a : 1 + 1 = 2 := rfl
) def b : Nat := 1
theorem c : b = 1 := rfl
theorem last (n : Nat) : n + 0 = n := rfl
-- lsp-edits: next version
theorem a : 1 + 1 = 2 := foo +
) def b : Nat := 1
theorem c : b = 1 := rfl
theorem last (n : Nat) : n + 0 = n := rfl
-- lsp-edits: next version
theorem a : 1 + 1 = 2 := id rfl
) def b : Nat := 1
theorem c : b = 1 := rfl
theorem last (n : Nat) : n + 0 = n := rfl
