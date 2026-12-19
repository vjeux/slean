import Lean

/-!
spec 027 FR18: the terms `omega` builds without the application builder (`le_of_le_of_eq` for an
inequality, the congruence lemmas of a linear combination's sums, differences, products and
negations, and `of_decide_eq_true` for an impossible constraint, for `bmod`'s bound on the
coefficients' length, for a product's constant factor and for the facts about a quotient or a
remainder by a power) are the ones Lean's `mkAppM` and `mkDecideProof` build: the hash of every
declaration below, the auxiliary theorems `omega` makes included, is the reference's.
-/

set_option Elab.async false

theorem lin (a b c : Int) (h1 : a + 2 * b ≤ c) (h2 : -(b - c) < a) (h3 : 0 ≤ b) : False := by omega

theorem hard (x y : Int) (h : 3 * x + 5 * y = 1) (h2 : 0 ≤ x) (h3 : x ≤ 1) : False := by omega

theorem quot (x : Int) (h : x / 4096 > 3) (h2 : x < 4096) : False := by omega

theorem pow (x k : Nat) (h : x % 2 ^ k ≥ 2 ^ k) : False := by omega

theorem pow_int (x : Int) (k : Nat) (h : x % 2 ^ k < 0) : False := by omega

open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  let mut out := #[]
  for (n, ci) in env.constants.map₂.toList do
    if [`lin, `hard, `quot, `pow, `pow_int].any (·.isPrefixOf n) then
      if let some v := ci.value? (allowOpaque := true) then
        out := out.push s!"{n}: {v.hash}"
  for l in out.qsort (· < ·) do IO.println l
