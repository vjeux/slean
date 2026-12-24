import Lean
/-! spec 023 FR114: a constant made on demand (`w.eq_1`) that one theorem's branch realized is realized again in the next
theorem's branch, which takes another name from that theorem's generator, as in Lean; after a `def` the constant is in the main
environment, and the next declaration takes none. Each message is the generator's index after the question.
(perf-corpus-lake: grh-lean's `OneFrame` had `_proof_1_5` for Lean's `_proof_1_6` while slean's own elaborator answered such
terms; 1.11.0 printed 2, 1, 1, 1, 1.) -/
def w (f : Nat → Nat) (n : Nat) (j : Nat) : Nat := if j < n then f j + w f n (j+1) else 0
termination_by n - j
theorem a1 (f : Nat → Nat) (j n : Nat) : w f n j = w f n j := by
  have h := w.eq_1 f n j
  run_tac do let g ← Lean.getDeclNGen; Lean.logInfo m!"a1 {g.idx}"
  rfl
theorem a2 (f : Nat → Nat) (j n : Nat) : w f n j = w f n j := by
  have h := w.eq_1 f n j
  run_tac do let g ← Lean.getDeclNGen; Lean.logInfo m!"a2 {g.idx}"
  have h := w.eq_1 f n j
  run_tac do let g ← Lean.getDeclNGen; Lean.logInfo m!"a2 again {g.idx}"
  rfl
def a3 (f : Nat → Nat) (j n : Nat) : Nat := by
  have h := w.eq_1 f n j
  run_tac do let g ← Lean.getDeclNGen; Lean.logInfo m!"a3 {g.idx}"
  exact 1
def a4 (f : Nat → Nat) (j n : Nat) : Nat := by
  have h := w.eq_1 f n j
  run_tac do let g ← Lean.getDeclNGen; Lean.logInfo m!"a4 {g.idx}"
  exact 1
