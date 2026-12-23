-- spec 043 FR6: Lean works a definition's equation out once and keeps it for the commands below. After an edit of the
-- body it's the new one's, as in stock Lean.
abbrev T : Type := Bool

theorem unrelated : 1 + 1 = 2 := rfl

#check @T.eq_1
theorem isBool : T = Bool := T.eq_1
#print axioms isBool
theorem byUnfold : T = Bool := by unfold T; rfl
-- lsp-edits: next version
-- spec 043 FR6: Lean works a definition's equation out once and keeps it for the commands below. After an edit of the
-- body it's the new one's, as in stock Lean.
abbrev T : Type := Nat

theorem unrelated : 1 + 1 = 2 := rfl

#check @T.eq_1
theorem isBool : T = Bool := T.eq_1
#print axioms isBool
theorem byUnfold : T = Bool := by unfold T; rfl
-- lsp-edits: next version
-- spec 043 FR6: Lean works a definition's equation out once and keeps it for the commands below. After an edit of the
-- body it's the new one's, as in stock Lean.
abbrev T : Type := Bool

theorem unrelated : 1 + 1 = 2 := rfl

#check @T.eq_1
theorem isBool : T = Bool := T.eq_1
#print axioms isBool
theorem byUnfold : T = Bool := by unfold T; rfl
