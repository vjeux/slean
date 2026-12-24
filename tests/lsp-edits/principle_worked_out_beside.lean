-- spec 043 FR27: `slow` asks for the induction principle long after `quick` had it worked out, and is given that. So it
-- has read the proof that the principle is made of.
def pick (n : Nat) (_ : n = n) : Nat := n
theorem less (n : Nat) (h : ¬ n < 2) : n / 2 < n := Nat.div_lt_self (by omega) (by omega)
noncomputable def g (n a b : Nat) : Nat :=
  if h : n < 2 then 0 else pick (g (n / 2) (a + 1) (b + 1)) (have _ := g (n / 2) a b; rfl)
termination_by n
decreasing_by all_goals exact less _ h

theorem unrelated : 1 + 1 = 2 := rfl

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem slow : ∀ n a b, 0 ≤ g n a b := by
  have : ∀ a ∈ List.range 60, ∀ b ∈ List.range 60, ∀ c ∈ List.range 12, (a + b + c) % 7 = (c + b + a) % 7 := by
    decide
  exact g.induct (fun _ _ _ => 0 ≤ g _ _ _) (fun _ _ _ _ => Nat.zero_le _)
    (fun n a b _ _ (_ : 0 ≤ g (n / 2) a b) => Nat.zero_le _)

theorem quick : True := by
  have := @g.induct
  trivial
-- lsp-edits: next version, spliced
-- spec 043 FR27: `slow` asks for the induction principle long after `quick` had it worked out, and is given that. So it
-- has read the proof that the principle is made of.
def pick (n : Nat) (_ : n = n) : Nat := n
theorem less (n : Nat) (h : ¬ n < 2) : n / 2 < n := Nat.div_lt_self (by omega) (by omega)
noncomputable def g (n a b : Nat) : Nat :=
  if h : n < 2 then 0 else pick (g (n / 2) (a + 1) (b + 1)) (have _ := g (n / 2) b a; rfl)
termination_by n
decreasing_by all_goals exact less _ h

theorem unrelated : 1 + 1 = 2 := rfl

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem slow : ∀ n a b, 0 ≤ g n a b := by
  have : ∀ a ∈ List.range 60, ∀ b ∈ List.range 60, ∀ c ∈ List.range 12, (a + b + c) % 7 = (c + b + a) % 7 := by
    decide
  exact g.induct (fun _ _ _ => 0 ≤ g _ _ _) (fun _ _ _ _ => Nat.zero_le _)
    (fun n a b _ _ (_ : 0 ≤ g (n / 2) a b) => Nat.zero_le _)

theorem quick : True := by
  have := @g.induct
  trivial
-- lsp-edits: next version, spliced
-- spec 043 FR27: `slow` asks for the induction principle long after `quick` had it worked out, and is given that. So it
-- has read the proof that the principle is made of.
def pick (n : Nat) (_ : n = n) : Nat := n
theorem less (n : Nat) (h : ¬ n < 2) : n / 2 < n := Nat.div_lt_self (by omega) (by omega)
noncomputable def g (n a b : Nat) : Nat :=
  if h : n < 2 then 0 else pick (g (n / 2) (a + 1) (b + 1)) (have _ := g (n / 2) a b; rfl)
termination_by n
decreasing_by all_goals exact less _ h

theorem unrelated : 1 + 1 = 2 := rfl

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem slow : ∀ n a b, 0 ≤ g n a b := by
  have : ∀ a ∈ List.range 60, ∀ b ∈ List.range 60, ∀ c ∈ List.range 12, (a + b + c) % 7 = (c + b + a) % 7 := by
    decide
  exact g.induct (fun _ _ _ => 0 ≤ g _ _ _) (fun _ _ _ _ => Nat.zero_le _)
    (fun n a b _ _ (_ : 0 ≤ g (n / 2) a b) => Nat.zero_le _)

theorem quick : True := by
  have := @g.induct
  trivial
