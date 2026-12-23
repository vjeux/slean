-- spec 043 FR6: a proof's own matcher and lemmas, which only the checked environment has. The edit changes the order of
-- two cases in a proof, and so the matcher's type: a command below that prints it is elaborated again.
theorem thm (n : Nat) (h : n = 0 ∨ n = 1) : n < 5 := by
  have : n ≤ 1 := match h with
    | .inl h => by omega
    | .inr h => by omega
  omega

theorem unrelated : 1 + 1 = 2 := rfl

#print thm.match_1_1
#print axioms thm
-- lsp-edits: next version
-- spec 043 FR6: a proof's own matcher and lemmas, which only the checked environment has. The edit changes the order of
-- two cases in a proof, and so the matcher's type: a command below that prints it is elaborated again.
theorem thm (n : Nat) (h : n = 0 ∨ n = 1) : n < 5 := by
  have : n ≤ 1 := match h with
    | .inr h => by omega
    | .inl h => by omega
  omega

theorem unrelated : 1 + 1 = 2 := rfl

#print thm.match_1_1
#print axioms thm
-- lsp-edits: next version
-- spec 043 FR6: a proof's own matcher and lemmas, which only the checked environment has. The edit changes the order of
-- two cases in a proof, and so the matcher's type: a command below that prints it is elaborated again.
theorem thm (n : Nat) (h : n = 0 ∨ n = 1) : n < 5 := by
  have : n ≤ 1 := match h with
    | .inl h => by omega
    | .inr h => by omega
  omega

theorem unrelated : 1 + 1 = 2 := rfl

#print thm.match_1_1
#print axioms thm
