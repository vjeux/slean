-- spec 043 FR27: the induction principle of a function holds what its proofs do with the induction hypothesis.

def pick (n : Nat) (_ : n = n) : Nat := n
theorem less (n : Nat) (h : ¬ n < 2) : n / 2 < n := Nat.div_lt_self (by omega) (by omega)
noncomputable def g (p : Nat × Nat) : Nat :=
  if h : p.1 < 2 then 0 else pick (g (p.1 / 2, p.2)) (have _ := g (p.1 / 2, 5); rfl)
termination_by p.1
decreasing_by all_goals exact less _ h

theorem unrelated : 1 + 1 = 2 := rfl

theorem first : True := by
  have := @g.induct
  trivial

theorem second (p : Nat × Nat) : 0 ≤ g p := by
  induction p using g.induct with
  | case1 => exact Nat.zero_le _
  | case2 => exact Nat.zero_le _
#check @g.induct
-- incr-edits: next version (spliced)
-- spec 043 FR27: the induction principle of a function holds what its proofs do with the induction hypothesis.

def pick (n : Nat) (_ : n = n) : Nat := n
theorem less (n : Nat) (h : ¬ n < 2) : n / 2 < n := Nat.div_lt_self (by omega) (by omega)
noncomputable def g (p : Nat × Nat) : Nat :=
  if h : p.1 < 2 then 0 else pick (g (p.1 / 2, p.2)) (have _ := g (p.1 / 2, 6); rfl)
termination_by p.1
decreasing_by all_goals exact less _ h

theorem unrelated : 1 + 1 = 2 := rfl

theorem first : True := by
  have := @g.induct
  trivial

theorem second (p : Nat × Nat) : 0 ≤ g p := by
  induction p using g.induct with
  | case1 => exact Nat.zero_le _
  | case2 => exact Nat.zero_le _
#check @g.induct
