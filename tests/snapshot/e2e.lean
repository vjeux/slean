-- spec 032: end-to-end tests of slean's proof-state snapshot RPC (`cargo xtask snapshot test`).
-- Each `sorry` is a hole the test captures and branches on; the test splices the candidates back
-- into this file and compares the reference Lean's verdicts with the snapshots'.

theorem add_comm' (a b : Nat) : a + b = b + a := by
  sorry

theorem and_intro' (p q : Prop) (hp : p) (hq : q) : p ∧ q := by
  sorry

theorem two_two : 2 + 2 = 4 := by
  sorry

theorem add_zero' (n : Nat) : n + 0 = n := by
  induction n with
  | zero => sorry
  | succ k ih => sorry

theorem lt_example (x : Nat) (h : x < 5) : x < 10 := by
  sorry

def double (n : Nat) : Nat := 2 * n

theorem double_eq (n : Nat) : double n = n + n := by
  sorry
