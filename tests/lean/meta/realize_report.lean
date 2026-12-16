import Lean
open Lean Meta

/-! Realizations (realizeConst's and realizeValue's reporting helpers) against Lean: equation
lemmas and unfolding lemmas of recursive and structural definitions realized on demand, a
private definition's lemmas, and their use by `rw`/`simp`. -/

def fib : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => fib n + fib (n + 1)

private def priv (n : Nat) : Nat := match n with
  | 0 => 1
  | n + 1 => 2 * priv n

#check @fib.eq_1
#check @fib.eq_3
#check @fib.eq_def
#check @priv.eq_2

example : fib 2 = 1 := by rw [fib.eq_3]; simp [fib]

example (n : Nat) : priv (n + 1) = 2 * priv n := by rw [priv]

#eval show MetaM Unit from do
  let eqns ← getEqnsFor? ``fib
  IO.println s!"{eqns}"
  IO.println s!"{(← getUnfoldEqnFor? ``fib)}"
