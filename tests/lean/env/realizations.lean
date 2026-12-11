import Lean
/-!
Realized constants (`Environment.realizeConst`/`realizeValue`): equation lemmas, unfolding
lemmas and functional induction principles are added on demand, from whichever environment
branch first asks, including theorem bodies elaborated in parallel tasks.
-/
open Lean Meta Elab Command

def fib : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => fib n + fib (n + 1)

def ack : Nat → Nat → Nat
  | 0, n => n + 1
  | m + 1, 0 => ack m 1
  | m + 1, n + 1 => ack m (ack (m + 1) n)
termination_by m n => (m, n)

-- Several parallel theorem bodies realize the same lemmas.
theorem fib_two : fib 2 = 1 := by rw [fib, fib, fib]
theorem fib_three : fib 3 = 2 := by simp [fib]
theorem fib_four : fib 4 = 3 := by unfold fib; simp [fib]
theorem ack_zero (n : Nat) : ack 0 n = n + 1 := by rw [ack]
theorem ack_one (n : Nat) : ack 1 n = n + 2 := by
  induction n with
  | zero => simp [ack]
  | succ n ih => simp [ack, ih]

#check @fib.eq_1
#check @fib.eq_3
#check @fib.eq_def
#check @fib.induct
#check @ack.eq_def
#check @ack.induct
#print axioms ack_one

-- The realized constants are in the environment afterwards, on the main branch.
run_cmd do
  let env ← getEnv
  for n in [``fib.eq_1, ``fib.eq_2, ``fib.eq_3, ``fib.eq_def, ``fib.induct, ``ack.eq_def, ``ack.induct, ``fib_four] do
    logInfo m!"{n}: contains {env.contains n}, find? {(env.find? n).isSome}, \
      kind {(env.find? n).map (fun c => c.isTheorem)}"

-- Realizing again from a later command reuses the first realization.
theorem fib_five : fib 5 = 5 := by simp [fib]
#check @fib.eq_2
