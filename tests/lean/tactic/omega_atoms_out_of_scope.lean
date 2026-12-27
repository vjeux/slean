import Lean
/-!
spec 027 FR18: an atom that `omega` finds in one case of a split and that names the case's hypothesis (`h.choose`, where the case is
`h : ∃ k, …`). `CanonM` keeps it, so in a later case `Exists.choose` of that one's hypothesis is still the first one's, about a variable that isn't
there any more. `mkAppM` refuses a term with such an atom, and Lean's message says which. slean builds the same proof once for several uses,
but not across cases in which other atoms are in scope. The last ones have a case whose hypothesis is a local instance that says which `Decidable`
instance is found. What's printed is what each call says or proves, and how many names it takes.
-/
open Lean Meta Elab Tactic
set_option pp.funBinderTypes true
set_option pp.proofs true
set_option linter.unusedVariables false
set_option warn.classDefReducibility false

elab "says " t:tacticSeq : tactic => do
  let env ← getEnv
  let before := (← getNGen).idx
  let r ← try evalTactic t; pure m!"closed" catch e => pure m!"error: {e.toMessageData}"
  let mut m := m!"{r}\n{(← getNGen).idx - before} names"
  for (n, c) in (← getEnv).constants.map₂.toList do
    unless env.contains n do m := m ++ m!"\n{n}: {c.type.hash} {(c.value? (allowOpaque := true)).map (·.hash)}"
  logInfo m
  unless (← getUnsolvedGoals).isEmpty do evalTactic (← `(tactic| all_goals sorry))

variable (a b : Nat) (i j k l x y : Int) (gi : Int → Int) (pr : Int → Prop)

-- the `∃` is a case of a split, in both cases of another one
example (h0 : ¬(((-1 : Int) / 3) ≤ (if k ≤ (-3 : Int) then (7 : Int) else (a : Int)))) (h3 : gi j = -1 ∨ ∃ k, pr k ∧ k ≤ l) :
    (if (a : Int) ≤ (1 : Int) then j else j) ≤ 0 := by says omega
example (h0 : (if k ≤ -3 then (7 : Int) else a) < 0) (h3 : gi j = -1 ∨ ∃ k, pr k ∧ k ≤ l) (h : i ≤ 1 ∨ i ≤ 2) (h' : i = 5 → False) : False := by says omega
example (h0 : k - k = 0 → a = 0) (h3 : j = -1 ∨ ∃ k, pr k ∧ k ≤ l) (h : i ≤ 1 ∨ i ≤ 2) (h' : i = 5) : False := by says omega
example (c : x - y ≤ 0 ∨ x - y ≤ -1) (c' : 1 ≤ x - y ∨ 2 ≤ x - y) (h3 : j = -1 ∨ ∃ k, pr k ∧ k ≤ l) (h : i ≤ 1 ∨ i ≤ 2) : False := by says omega
example (c : x - y = 0 ∨ x - y = -1) (c' : x - y = 1 ∨ x - y = 2) (h3 : j = -1 ∨ ∃ k, pr k ∧ k = l) (h : i = 1 ∨ i = 2) : False := by says omega
example (c : x = 0 ∨ x = -1) (c' : x = 1 ∨ x = 2) (h3 : j = -1 ∨ ∃ k, pr k ∧ k = l) (h : i = 1 ∨ i = 2) : False := by says omega
set_option trace.omega true in
example (c : x = 0 ∨ x = -1) (c' : x = 1 ∨ x = 2) (h3 : j = -1 ∨ ∃ k, pr k ∧ k = l) (h : i = 1 ∨ i = 2) : False := by says omega
-- outside of a split: the atom is in scope everywhere
example (c : x - y ≤ 0 ∨ x - y ≤ -1) (c' : 1 ≤ x - y ∨ 2 ≤ x - y) (h3 : ∃ k, pr k ∧ k ≤ l) (h : i ≤ 1 ∨ i ≤ 2) : False := by says omega
-- past the tenth atom
example (c : x - y ≤ 0 ∨ x - y ≤ -1) (c' : 1 ≤ x - y ∨ 2 ≤ x - y) (h3 : j = -1 ∨ ∃ k, pr k ∧ k ≤ l) (h : i ≤ 1 ∨ i ≤ 2)
    (h4 : gi 1 + gi 2 + gi 3 + gi 4 + gi 5 + gi 6 + gi 7 + gi 8 + gi 9 ≤ 0) : False := by says omega
-- one in the other's scope
example (c : x - y ≤ 0 ∨ x - y ≤ -1) (c' : 1 ≤ x - y) (h3 : (∃ k, pr k ∧ k ≤ l) ∨ ∃ k, pr (k + 1) ∧ k ≤ j) (h : i ≤ 1 ∨ i ≤ 2) : False := by says omega
example (c : x ≤ 0 ∨ x ≤ -1) (c' : 1 ≤ x) (h3 : (∃ k, pr k ∧ ∃ m, pr (m - k) ∧ m ≤ k) ∨ j ≤ 3) (h : i ≤ 1 ∨ i ≤ 2) : False := by says omega

/-- A case's hypothesis that decides which instances are found in it. -/
class Flag : Prop where
  yes : True
@[instance 20000] abbrev orByFlag [Flag] (p q : Prop) [Decidable p] [Decidable q] : Decidable (p ∨ q) := instDecidableOr
@[instance 20000] abbrev eqByFlag [Flag] (a b : Bool) : Decidable (a = b) := instDecidableEqBool a b
-- the product's proof has the instance for `x.isZero ∨ y.isZero`: another one in the case with the flag
example (m : 1 ≤ 7 * y) (h' : 5 * y ≤ 0 ∨ 5 * y ≤ -1) (h : x ≤ 1 ∨ Flag) : False := by says omega
example (m : 1 ≤ 7 * y) (h' : 5 * y ≤ 0 ∨ 5 * y ≤ -1) (h : y ≤ 9 ∨ Flag) : False := by says omega
example (m : 1 ≤ 7 * y) (h' : 5 * y ≤ 0 ∨ 5 * y ≤ -1) (h : Flag ∨ y ≤ 9) : False := by says omega
example (m : 1 ≤ 7 * y) (h' : 5 * y ≤ 0 ∨ 5 * y ≤ -1) (h : y ≤ 9 ∨ Flag) (g : y ≤ 11 ∨ Flag) : False := by says omega
example (h : x ≤ 1 ∨ Flag) (h' : y ≤ 0 ∨ y ≤ -1) (h'' : 1 ≤ y) : False := by says omega
example (h' : y ≤ 0 ∨ y ≤ -1) (h : x ≤ 1 ∨ Flag) (h'' : 1 ≤ y) : False := by says omega
example (h : (x ≤ 1 ∨ Flag) ∧ (i ≤ 1 ∨ Flag)) (h' : 5 * y ≤ 0 ∨ 5 * y ≤ -1) (c : j ≤ 0 ∨ j ≤ 1) (h'' : (3 * a : Int) ≤ 7 * y - 1) (d : a / 4 = 2 ∨ 5 < a) : False := by
  says omega
