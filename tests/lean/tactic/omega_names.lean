import Lean
/-!
spec 027 FR18: `omega` takes as many names from the generator as Lean's does, whether it closes the goal or not. Its proofs are made by
`mkAppM` and `mkDecideProof`, which take one for each implicit argument and instance; a proof that is used again is made again. Until
Dec 24, 2026 slean built these terms directly and took none, so whatever came after an `omega` had other numbers: which of a map's
entries came first, and the order in which a compiled function's join points take their parameters.
-/
set_option linter.unusedVariables false
open Lean Elab Tactic

/-- Runs `t`, and says how many names it took and by how much it moved the metavariables' own numbers. -/
elab "count " t:tacticSeq : tactic => do
  let (names, mvars) := ((← getNGen), (← getMCtx).mvarCounter)
  let say (how : String) : TacticM Unit := do
    let now ← getNGen
    logInfo m!"{how}: {now.idx - names.idx} names, {now.namePrefix == names.namePrefix}, {(← getMCtx).mvarCounter - mvars}"
  try evalTactic t catch e => say "failed"; throw e
  say "done"

-- Inequalities, equations, sums, differences, negation, a constant factor.
example (x y : Int) (h : x < y) (k : y < x + 1) : False := by count omega
example (x y : Nat) (h : x + 2 * y = 7) (k : y = x + 5) : False := by count omega
example (x y z : Int) (h : x + y - z = 3) (k : z - y ≤ -x + 2) (l : 3 * z ≥ -(2 * y)) : x + y ≥ 3 + z := by count omega
example (a b c : Nat) (h : a ≤ b) (k : b ≤ c) (l : c ≤ a) : a = c := by count omega
example (x : Int) (h : -5 * x ≤ 7) (k : 5 * x ≤ -9) : False := by count omega

-- Quotients, remainders, powers.
example (x : Nat) (h : x / 3 = 2) : x < 9 := by count omega
example (x : Int) : x % 7 < 7 ∧ 0 ≤ x % 7 := by count omega
example (x : Nat) : x % 2 ^ 5 < 32 := by count omega
example (x y : Int) (h : x / 4 = y) (k : x % 4 = 1) : x = 4 * y + 1 := by count omega
example (x : Int) (h : x / (-3) = 2) : x ≤ -4 := by count omega

-- A hard equality, which `bmod` solves, and one without a solution.
example (x y : Int) (h : 7 * x + 12 * y = 1) (k : 0 ≤ x) (l : x ≤ 4) : x = -5 + 12 * ((x + 5) / 12) := by count omega
example (x y : Int) (h : 6 * x + 9 * y = 5) : False := by count omega

-- Proofs used more than once, and in each branch of a case split.
example (a b c d : Int) (h1 : a + b ≤ 3) (h2 : a - b ≤ 1) (h3 : c - 2 * a ≤ -4) (h4 : d ≤ c + b) (h5 : 2 * d ≥ 7 * a) (h6 : a ≥ 1) : c ≤ 0 := by count omega
example (x y : Nat) (h : x ≠ y) (k : x ≤ y + 1) (l : y ≤ x) : x = y + 1 := by count omega
example (x y z : Nat) (h : x = 1 ∨ y = 2 ∨ z = 3) (k : x + y + z = 0) : False := by count omega
example (x y z : Int) (h : ¬ (x < y ∧ y < z)) (k : x < y) (l : z - 1 = y ∨ z > y + 2) : False := by count omega
example (x y : Int) : (x < y ↔ ¬ y ≤ x) := by count omega

-- `min`, `max`, `if`, casts, subtraction in `Nat`, `Fin`, `BitVec`.
example (x y : Nat) : min x y ≤ max x y := by count omega
example (x : Int) : (if x < 0 then -x else x) ≥ 0 := by count omega
example (a b : Nat) (h : a - b = 0) (k : b < a) : False := by count omega
example (i : Fin 5) (h : (i : Nat) > 4) : False := by count omega
example (x : BitVec 8) (h : x.toNat ≥ 256) : False := by count omega
example (xs : Array Nat) (i : Nat) (h : i < xs.size) : i < xs.size + 1 := by count omega
example (x : Int) (h : x.natAbs = 3) (k : x > 3) : False := by count omega

-- Atoms past the tenth.
example (a b c d e f g h i j k l m : Int) (h1 : a + b + c + d + e + f + g + h + i + j + k + l + m = 0) (h2 : k > l) (h3 : l > k) : False := by count omega
example (f : Nat → Int) (h : f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 = 1) (k : f 11 < f 10) (l : f 10 < f 11) : False := by count omega

-- It fails.
example (x y : Nat) (h : x ≤ y) : x < y := by count omega
example (x y : Int) (h : x * y = 3) (k : y / x ≥ 2) : x < 3 := by count omega

-- A second one in the same proof finds what the first one left in the caches.
example (x y : Nat) (h : x < y) : x ≤ y ∧ x + 1 ≤ y := by
  constructor
  count omega
  count omega
example (xs : List Nat) (i : Nat) (h : i < xs.length) : i + 1 ≤ xs.length ∧ i ≤ xs.length := by
  count exact ⟨by omega, by omega⟩

-- Another `Decidable` instance.
instance (priority := high) mine (a b : Int) : Decidable (a < b) := if h : a < b then isTrue h else isFalse h
example (x : Int) : x % 2 ^ 3 < 8 := by count omega
example [∀ p, Decidable p] (x y : Int) (h : x / 2 = y) : 2 * y ≤ x := by count omega

-- What comes after one: a termination proof, and the names in a message.
def half (n : Nat) : Nat := if n < 2 then 0 else 1 + half (n - 2)
termination_by n
decreasing_by count omega
#eval show CoreM Unit from do logInfo m!"{(← getNGen).idx}"
example (x : Nat) : ∃ y, x < y := by
  have : x < x + 1 := by omega
  refine ⟨?_, ?_⟩
  count skip
