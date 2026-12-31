-- spec 043 FR39: an `example` runs again since a definition above is another one, and leaves nothing as before. What the linter for unused `simp` arguments says of it is another thing now.
def q : Prop := True
def p : Prop := q
theorem between : 1 = 1 := rfl
example : p := by simp [p, q]
theorem below : 2 = 2 := rfl
-- lsp-edits: next version
def q : Prop := True
def p : Prop := True
theorem between : 1 = 1 := rfl
example : p := by simp [p, q]
theorem below : 2 = 2 := rfl
-- lsp-edits: next version
def q : Prop := True
def p : Prop := q
theorem between : 1 = 1 := rfl
example : p := by simp [p, q]
theorem below : 2 = 2 := rfl
