import Lean
/-!
spec 027 FR19: a tactic may ask `Meta.check` of the proof that `omega` found, as LNSym's `simp_mem` does. For an atom past the
tenth the proof looks the atom up in the list of atoms, and `Meta` must not compare it with the list's first one on the way: here
it's a quotient by 2^64 of a sum with 2^64 - 16, whose comparison with a variable counts all of that down, as long as
`maxRecDepth` lets it.
-/

open Lean Meta Elab Tactic in
/-- `omega`'s own proof, not the theorem that the tactic makes of it, and `Meta.check` on it. -/
elab "checked_omega" : tactic => withMainContext do
  let goal ← getMainGoal
  let proof ← mkFreshExprSyntheticOpaqueMVar (.const ``False [])
  Omega.omega (← getLocalHyps).toList proof.mvarId! {}
  let proof ← instantiateMVars proof
  check proof
  goal.assign proof
  replaceMainGoal []

theorem quotient (y a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : Nat)
    (h0 : a0 + a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 + a9 = 0)
    (h : (y + 18446744073709551600) / 18446744073709551616 < a9) : False := by
  checked_omega

theorem quotient_of_a_small_number (y a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : Nat)
    (h0 : a0 + a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 + a9 = 0)
    (h : (y + 1000) / 1001 < a9) : False := by
  checked_omega

theorem remainder (y a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : Nat)
    (h0 : a0 + a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 + a9 = 0)
    (h : (y + (2 ^ 64 - 16 % 2 ^ 64)) % 2 ^ 64 < a9) : False := by
  checked_omega

/-- What `(x - 16#64 + 12#64).toNat` becomes. -/
theorem remainder_twice (y a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : Nat)
    (h0 : a0 + a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 + a9 + a10 = 0)
    (h : ((y + (2 ^ 64 - 16 % 2 ^ 64)) % 2 ^ 64 + 12) % 2 ^ 64 < a9) : False := by
  checked_omega

theorem before_the_tenth (y a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : Nat)
    (h : (y + 18446744073709551600) / 18446744073709551616 < a9)
    (h0 : a0 + a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 + a9 = 0) : False := by
  checked_omega

/-- `max` becomes an `if`, which a kernel would unfold (tests/lean/tactic/omega_atom_lookup.lean). -/
theorem a_definition (y z a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : Nat)
    (h0 : a0 + a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 + a9 = 0) (h : max y z < y + a9) : False := by
  checked_omega

#print axioms quotient
#print axioms quotient_of_a_small_number
#print axioms remainder
#print axioms remainder_twice
#print axioms before_the_tenth
#print axioms a_definition
