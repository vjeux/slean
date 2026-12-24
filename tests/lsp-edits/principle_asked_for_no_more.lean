-- spec 043 FR27: the command that had the induction principle worked out doesn't ask for it any more. The one below was
-- given it then, and stays. The next edit is of the proof that the principle was made of.
def pick (n : Nat) (_ : n = n) : Nat := n
theorem less (n : Nat) (h : ¬ n < 2) : n / 2 < n := Nat.div_lt_self (by omega) (by omega)
noncomputable def g (n a b : Nat) : Nat :=
  if h : n < 2 then 0 else pick (g (n / 2) (a + 1) (b + 1)) (have _ := g (n / 2) a b; rfl)
termination_by n
decreasing_by all_goals exact less _ h

theorem unrelated : 1 + 1 = 2 := rfl

theorem asks : True := by
  have := @g.induct
  trivial

theorem between (a b : Nat) : a + b = b + a := Nat.add_comm a b

#check @g.induct
-- lsp-edits: next version
-- spec 043 FR27: the command that had the induction principle worked out doesn't ask for it any more. The one below was
-- given it then, and stays. The next edit is of the proof that the principle was made of.
def pick (n : Nat) (_ : n = n) : Nat := n
theorem less (n : Nat) (h : ¬ n < 2) : n / 2 < n := Nat.div_lt_self (by omega) (by omega)
noncomputable def g (n a b : Nat) : Nat :=
  if h : n < 2 then 0 else pick (g (n / 2) (a + 1) (b + 1)) (have _ := g (n / 2) a b; rfl)
termination_by n
decreasing_by all_goals exact less _ h

theorem unrelated : 1 + 1 = 2 := rfl

theorem asks : True := by
  trivial

theorem between (a b : Nat) : a + b = b + a := Nat.add_comm a b

#check @g.induct
-- lsp-edits: next version, spliced
-- spec 043 FR27: the command that had the induction principle worked out doesn't ask for it any more. The one below was
-- given it then, and stays. The next edit is of the proof that the principle was made of.
def pick (n : Nat) (_ : n = n) : Nat := n
theorem less (n : Nat) (h : ¬ n < 2) : n / 2 < n := Nat.div_lt_self (by omega) (by omega)
noncomputable def g (n a b : Nat) : Nat :=
  if h : n < 2 then 0 else pick (g (n / 2) (a + 1) (b + 1)) (have _ := g (n / 2) b a; rfl)
termination_by n
decreasing_by all_goals exact less _ h

theorem unrelated : 1 + 1 = 2 := rfl

theorem asks : True := by
  trivial

theorem between (a b : Nat) : a + b = b + a := Nat.add_comm a b

#check @g.induct
-- lsp-edits: next version, spliced
-- spec 043 FR27: the command that had the induction principle worked out doesn't ask for it any more. The one below was
-- given it then, and stays. The next edit is of the proof that the principle was made of.
def pick (n : Nat) (_ : n = n) : Nat := n
theorem less (n : Nat) (h : ¬ n < 2) : n / 2 < n := Nat.div_lt_self (by omega) (by omega)
noncomputable def g (n a b : Nat) : Nat :=
  if h : n < 2 then 0 else pick (g (n / 2) (a + 1) (b + 1)) (have _ := g (n / 2) a b; rfl)
termination_by n
decreasing_by all_goals exact less _ h

theorem unrelated : 1 + 1 = 2 := rfl

theorem asks : True := by
  trivial

theorem between (a b : Nat) : a + b = b + a := Nat.add_comm a b

#check @g.induct
