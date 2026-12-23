/-! spec 023 FR114: a term's elaboration logs what Lean's does: `checkExponent`'s warning about a large exponent
(`exponentiation.threshold`), once where the exponent is first met, for a rule of `rw` as for any other term. -/

theorem y (i : Nat) (h : i < 6400) : ((2 : Nat) ^ 6400 - 1).testBit i = true := by
  rewrite [Nat.testBit_two_pow_sub_one]; exact decide_eq_true h

theorem x (i j : Nat) (q : j < 6400) (p : decide (j = i) = true) : ((2 : Nat) ^ 6400 - 1).testBit i = true := by
  rw [Nat.testBit_two_pow_sub_one, ← of_decide_eq_true p]; exact decide_eq_true q

example (f : Nat → Nat) (h : f (2 ^ 1000) = 0) : f (2 ^ (999 + 1)) = 0 := by rw [h]
