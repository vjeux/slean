-- spec 043 FR5: the kernel reduces a recursor on a proof of `Acc` only by unfolding the theorem
-- proving it. A later declaration whose check did reads the edited proof, and is elaborated again;
-- the ones before it, whose checks did not, are given back.
axiom cheat (p : Prop) : p

theorem acc_zero : Acc (fun a b : Nat => a < b) 0 := by
  constructor
  intro y h
  exact absurd h (Nat.not_lt_zero y)

theorem before (n : Nat) : n + 0 = n := by
  simp

theorem uses_it : Acc (fun a b : Nat => a < b) 0 ∧ True := by
  exact ⟨acc_zero, trivial⟩

abbrev reduced : Nat :=
  @Acc.rec Nat (fun a b => a < b) (fun _ _ => Nat) (fun _ _ _ => 5) 0 acc_zero

theorem reduces : reduced = 5 := by
  decide +kernel

theorem last (n : Nat) : 0 + n = n := by
  simp
-- incr-edits: next version (spliced)
-- spec 043 FR5: the kernel reduces a recursor on a proof of `Acc` only by unfolding the theorem
-- proving it. A later declaration whose check did reads the edited proof, and is elaborated again;
-- the ones before it, whose checks did not, are given back.
axiom cheat (p : Prop) : p

theorem acc_zero : Acc (fun a b : Nat => a < b) 0 := by
  constructor
  intro y h
  exfalso
  exact Nat.not_lt_zero y h

theorem before (n : Nat) : n + 0 = n := by
  simp

theorem uses_it : Acc (fun a b : Nat => a < b) 0 ∧ True := by
  exact ⟨acc_zero, trivial⟩

abbrev reduced : Nat :=
  @Acc.rec Nat (fun a b => a < b) (fun _ _ => Nat) (fun _ _ _ => 5) 0 acc_zero

theorem reduces : reduced = 5 := by
  decide +kernel

theorem last (n : Nat) : 0 + n = n := by
  simp
-- incr-edits: next version (spliced)
-- spec 043 FR5: the kernel reduces a recursor on a proof of `Acc` only by unfolding the theorem
-- proving it. A later declaration whose check did reads the edited proof, and is elaborated again;
-- the ones before it, whose checks did not, are given back.
axiom cheat (p : Prop) : p

theorem acc_zero : Acc (fun a b : Nat => a < b) 0 := by
  exact cheat _

theorem before (n : Nat) : n + 0 = n := by
  simp

theorem uses_it : Acc (fun a b : Nat => a < b) 0 ∧ True := by
  exact ⟨acc_zero, trivial⟩

abbrev reduced : Nat :=
  @Acc.rec Nat (fun a b => a < b) (fun _ _ => Nat) (fun _ _ _ => 5) 0 acc_zero

theorem reduces : reduced = 5 := by
  decide +kernel

theorem last (n : Nat) : 0 + n = n := by
  simp
-- incr-edits: next version (spliced)
-- spec 043 FR5: the kernel reduces a recursor on a proof of `Acc` only by unfolding the theorem
-- proving it. A later declaration whose check did reads the edited proof, and is elaborated again;
-- the ones before it, whose checks did not, are given back.
axiom cheat (p : Prop) : p

theorem acc_zero : Acc (fun a b : Nat => a < b) 0 := by
  exact ⟨_, fun y h => absurd h (Nat.not_lt_zero y)⟩

theorem before (n : Nat) : n + 0 = n := by
  simp

theorem uses_it : Acc (fun a b : Nat => a < b) 0 ∧ True := by
  exact ⟨acc_zero, trivial⟩

abbrev reduced : Nat :=
  @Acc.rec Nat (fun a b => a < b) (fun _ _ => Nat) (fun _ _ _ => 5) 0 acc_zero

theorem reduces : reduced = 5 := by
  decide +kernel

theorem last (n : Nat) : 0 + n = n := by
  simp
