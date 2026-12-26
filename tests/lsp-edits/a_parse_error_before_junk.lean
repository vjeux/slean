-- spec 043 FR31: `#print` alone ends at the junk behind it, and says so. Nothing else of what it leaves tells it but
-- the parser's state.
#print
) def b : Nat := 1
theorem c : b = 1 := rfl
theorem last (n : Nat) : n + 0 = n := rfl
-- lsp-edits: next version
#print Nat
) def b : Nat := 1
theorem c : b = 1 := rfl
theorem last (n : Nat) : n + 0 = n := rfl
-- lsp-edits: next version
#print
) def b : Nat := 1
theorem c : b = 1 := rfl
theorem last (n : Nat) : n + 0 = n := rfl
-- lsp-edits: next version
#print Int
) def b : Nat := 1
theorem c : b = 1 := rfl
theorem last (n : Nat) : n + 0 = n := rfl
