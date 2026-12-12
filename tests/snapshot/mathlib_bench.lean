import Mathlib

-- spec 032: the Mathlib benchmark of slean's proof-state snapshot RPC
-- (`cargo xtask snapshot bench --file tests/snapshot/mathlib_bench.lean
--   --candidates tests/snapshot/mathlib_candidates.txt --mathlib <checkout>`).
-- Four holes, each solved by at least one of the seven candidates.

theorem bench_sq_ineq (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : 2 * a * b ≤ a ^ 2 + b ^ 2 := by
  sorry

theorem bench_nat_lt (a b : ℕ) (h : a ≤ b) : a < b + 1 := by
  sorry

theorem bench_set_sub (α : Type) (s t : Set α) : s ∩ t ⊆ s ∪ t := by
  sorry

theorem bench_pos (x : ℝ) (h : 0 < x) : 0 < x ^ 2 + x := by
  sorry
