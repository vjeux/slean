-- spec 043 FR5: an edited theorem whose statement is an `Acc` (a proposition whose recursor
-- the kernel reduces only on a constructor) declines: a later check may have reduced its proof.

theorem acc_zero : Acc (fun a b : Nat => a < b) 0 := by
  constructor
  intro y h
  exact absurd h (Nat.not_lt_zero y)

theorem later (n : Nat) : n + 0 = n := by
  simp
-- incr-edits: next version (declined)
-- spec 043 FR5: an edited theorem whose statement is an `Acc` (a proposition whose recursor
-- the kernel reduces only on a constructor) declines: a later check may have reduced its proof.

theorem acc_zero : Acc (fun a b : Nat => a < b) 0 := by
  constructor
  intro y h
  exfalso
  exact Nat.not_lt_zero y h

theorem later (n : Nat) : n + 0 = n := by
  simp
