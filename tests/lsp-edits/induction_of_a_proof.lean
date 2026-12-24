-- spec 043 FR27: the induction principle of a function holds what its proofs do with the induction hypothesis. After an
-- edit of such a proof whoever asks for the principle gets the new one. A proof that only fits the old one is refused.
def pick (n : Nat) (_ : n = n) : Nat := n
theorem less (n : Nat) (h : ¬ n < 2) : n / 2 < n := Nat.div_lt_self (by omega) (by omega)
noncomputable def g (n a b : Nat) : Nat :=
  if h : n < 2 then 0 else pick (g (n / 2) (a + 1) (b + 1)) (have _ := g (n / 2) a b; rfl)
termination_by n
decreasing_by all_goals exact less _ h

theorem unrelated : 1 + 1 = 2 := rfl

theorem first : True := by
  have := @g.induct
  trivial

theorem second (n a b : Nat) : 0 ≤ g n a b :=
  g.induct (fun _ _ _ => 0 ≤ g _ _ _) (fun _ _ _ _ => Nat.zero_le _)
    (fun n a b _ _ (_ : 0 ≤ g (n / 2) a b) => Nat.zero_le _) n a b

#check @g.induct
-- lsp-edits: next version, spliced
-- spec 043 FR27: the induction principle of a function holds what its proofs do with the induction hypothesis. After an
-- edit of such a proof whoever asks for the principle gets the new one. A proof that only fits the old one is refused.
def pick (n : Nat) (_ : n = n) : Nat := n
theorem less (n : Nat) (h : ¬ n < 2) : n / 2 < n := Nat.div_lt_self (by omega) (by omega)
noncomputable def g (n a b : Nat) : Nat :=
  if h : n < 2 then 0 else pick (g (n / 2) (a + 1) (b + 1)) (have _ := g (n / 2) b a; rfl)
termination_by n
decreasing_by all_goals exact less _ h

theorem unrelated : 1 + 1 = 2 := rfl

theorem first : True := by
  have := @g.induct
  trivial

theorem second (n a b : Nat) : 0 ≤ g n a b :=
  g.induct (fun _ _ _ => 0 ≤ g _ _ _) (fun _ _ _ _ => Nat.zero_le _)
    (fun n a b _ _ (_ : 0 ≤ g (n / 2) a b) => Nat.zero_le _) n a b

#check @g.induct
-- lsp-edits: next version, spliced
-- spec 043 FR27: the induction principle of a function holds what its proofs do with the induction hypothesis. After an
-- edit of such a proof whoever asks for the principle gets the new one. A proof that only fits the old one is refused.
def pick (n : Nat) (_ : n = n) : Nat := n
theorem less (n : Nat) (h : ¬ n < 2) : n / 2 < n := Nat.div_lt_self (by omega) (by omega)
noncomputable def g (n a b : Nat) : Nat :=
  if h : n < 2 then 0 else pick (g (n / 2) (a + 1) (b + 1)) (have _ := g (n / 2) a b; rfl)
termination_by n
decreasing_by all_goals exact less _ h

theorem unrelated : 1 + 1 = 2 := rfl

theorem first : True := by
  have := @g.induct
  trivial

theorem second (n a b : Nat) : 0 ≤ g n a b :=
  g.induct (fun _ _ _ => 0 ≤ g _ _ _) (fun _ _ _ _ => Nat.zero_le _)
    (fun n a b _ _ (_ : 0 ≤ g (n / 2) a b) => Nat.zero_le _) n a b

#check @g.induct
