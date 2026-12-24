-- spec 043 FR6: `omega` puts what it found into a lemma of its own, which the other proof doesn't have. The command
-- below asks for the lemma.
theorem foo (a b : Nat) (h : a < b) : a + 1 ≤ b := by omega

theorem unrelated : 1 + 1 = 2 := rfl

#check @foo._proof_1_1
-- lsp-edits: next version
-- spec 043 FR6: `omega` puts what it found into a lemma of its own, which the other proof doesn't have. The command
-- below asks for the lemma.
theorem foo (a b : Nat) (h : a < b) : a + 1 ≤ b := by exact h

theorem unrelated : 1 + 1 = 2 := rfl

#check @foo._proof_1_1
-- lsp-edits: next version
-- spec 043 FR6: `omega` puts what it found into a lemma of its own, which the other proof doesn't have. The command
-- below asks for the lemma.
theorem foo (a b : Nat) (h : a < b) : a + 1 ≤ b := by omega

theorem unrelated : 1 + 1 = 2 := rfl

#check @foo._proof_1_1
