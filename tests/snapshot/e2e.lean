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

-- Term-mode holes: a candidate goes back into the file as `(by …)`.
theorem term_hole (n : Nat) : 0 + n = n := sorry

theorem term_hole_arg (a b : Nat) (h : a = b) : b = a := Eq.symm sorry

theorem term_in_tactic (x : Nat) (h : x < 3) : x ≤ 3 := by
  exact Nat.le_of_lt sorry

theorem have_hole (a b : Nat) (h : a ≤ b) : a < b + 1 := by
  have h2 : a ≤ b := sorry
  omega

theorem calc_hole (a b c : Nat) (h1 : a = b) (h2 : b = c) : a = c :=
  calc a = b := sorry
    _ = c := h2

theorem fun_hole : ∀ n : Nat, n + 0 = n := fun n => sorry

theorem match_hole (n : Nat) : n * 1 = n :=
  match n with
  | 0 => sorry
  | k + 1 => by simp

-- A data hole: a closed candidate is kernel-checked as a definition, not a theorem.
def data_hole : Nat → Nat := sorry
