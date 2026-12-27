import Lean
/-!
spec 027 FR80: `grind` tries the terms of a goal at each of a theorem's patterns, and slean leaves those out that a look at the classes says can't match.
Patterns of every kind, several to a theorem, with variables that they share: a constraint for later before a variable that has a value, a ground term
that's equal to an argument only by `isDefEq` (before such a variable and behind it), an offset, a generalized pattern, terms with more and with fewer
arguments than the pattern, and one variable twice. What's printed: whether the goal is closed, how many names were taken by the end, the instances in
their order with the generation of each, and the proof.
-/
open Lean Meta Elab Tactic

/-- `t`, and how many names it took. -/
elab "counted " t:tacticSeq : tactic => do
  let env ← getEnv
  let before := (← getNGen).idx
  let r ← try evalTactic t; pure m!"closed" catch e => pure m!"error: {(← e.toMessageData.toString).take 60}"
  let mut m := m!"{r}, {(← getNGen).idx - before} names"
  for (n, c) in (← getEnv).constants.map₂.toList do
    unless env.contains n do m := m ++ m!"\n{n}: {c.type.hash} {(c.value? (allowOpaque := true)).map (·.hash)}"
  logInfo m
  unless (← getUnsolvedGoals).isEmpty do evalTactic (← `(tactic| all_goals sorry))

namespace Candidates
axiom A : Type
axiom f : A → A → A
axiom g : A → A
axiom k : Nat → A → A
axiom h : A → A → A → A
axiom p : A → A → Prop
axiom q : A → Prop
axiom r : Nat → A → Prop
axiom fn : A → A → A → A
axiom c : A
axiom d : A
@[instance] axiom inst : Inhabited A
set_option trace.grind.ematch.instance true
set_option linter.unusedVariables false
variable (a b a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ : A) (n m i j : Nat)

-- the second pattern has a variable of the first one's: last, first, and both
axiom trans₁ : ∀ x y z, p x y → p y z → p x z
grind_pattern trans₁ => p x y, p y z
example (h₁ : p a₁ a₂) (h₂ : p a₂ a₃) (h₃ : p a₃ a₄) (h₄ : p b₁ b₂) (h₅ : p b₂ b₃) (h₆ : p b₃ b₄) : p a₁ a₄ := by counted grind
example (h₁ : p a₁ a₂) (h₂ : p a₂ a₃) (h₃ : p a₃ a₄) (h₄ : p b₁ b₂) (h₅ : b₂ = a₁) (h₆ : a₄ = b₃) : p b₁ b₃ := by counted grind
example (h₁ : p a₁ a₂) (h₂ : p a₂ a₃) (h₄ : p b₁ b₂) : p a₁ b₂ := by counted grind
axiom back : ∀ x y, q (f x y) → q (f y x) → q x
grind_pattern back => f x y, f y x
example (h₁ : q (f a₁ a₂)) (h₂ : q (f a₂ a₁)) (h₃ : q (f a₃ a₂)) (h₄ : q (f a₃ a₄)) (h₅ : q (f b₁ a₁)) : q a₁ := by counted grind
example (h₁ : q (f a₁ a₂)) (h₂ : q (f b₂ b₁)) (h₃ : q (f a₃ a₂)) (e₁ : b₂ = a₂) (e₂ : b₁ = a₁) : q a₁ := by counted grind

-- a pattern of its own before and behind such a variable
axiom deep : ∀ x y z, q (f x y) → q (f (g z) y) → q (h x y z)
grind_pattern deep => f x y, f (g z) y
axiom deep' : ∀ x y z, q (f x y) → q (f x (g z)) → q (h z x y)
grind_pattern deep' => f x y, f x (g z)
example (h₁ : q (f a₁ a₂)) (h₂ : q (f (g a₃) a₂)) (h₃ : q (f (g a₄) b₁)) (h₄ : q (f b₂ b₁)) : q (h a₁ a₂ a₃) := by counted grind
example (h₁ : q (f a₁ a₂)) (h₂ : q (f a₁ (g a₃))) (h₃ : q (f b₁ (g a₄))) (h₄ : q (f b₂ b₁)) : q (h a₃ a₁ a₂) := by counted grind

-- a ground term: by its class, by `isDefEq`, and neither; before a variable that has a value and behind it
@[reducible] noncomputable def c' : A := c
abbrev four : Nat := 4
axiom ground₁ : ∀ x y, q (g x) → q (h x c y) → q y
grind_pattern ground₁ => g x, h x c y
axiom ground₂ : ∀ x y, q (g x) → q (h y x c) → q y
grind_pattern ground₂ => g x, h y x c
axiom ground₃ : ∀ x y, q (g x) → r (4 + 1) (h x y x) → r 5 (k 4 x) → q y
grind_pattern ground₃ => g x, h x y x, k 4 x
example (h₁ : q (g a₁)) (h₂ : q (h a₁ c a₂)) (h₃ : q (h a₃ c a₄)) (h₄ : q (h a₁ d a₃)) : q a₂ := by counted grind
example (h₁ : q (g a₁)) (h₂ : q (h a₁ c' a₂)) (h₃ : q (h a₃ c' a₄)) (h₄ : q (h a₁ d a₃)) : q a₂ := by counted grind
example (h₁ : q (g a₁)) (h₂ : q (h a₁ b a₂)) (h₃ : q (h a₃ d a₄)) (h₄ : b = c) : q a₂ := by counted grind
example (h₁ : q (g a₁)) (h₂ : q (h a₂ a₁ c)) (h₃ : q (h a₂ a₃ c)) (h₄ : q (h a₂ a₁ d)) (h₅ : q (h a₄ a₃ d)) : q a₂ := by counted grind
example (h₁ : q (g a₁)) (h₂ : q (h a₂ a₁ c')) (h₃ : q (h a₂ a₃ d)) (h₄ : q (h a₄ a₂ c')) : q a₂ := by counted grind
example (h₁ : q (g a₁)) (h₂ : r 5 (h a₁ a₂ a₁)) (h₃ : r 5 (k 4 a₁)) (h₄ : r 5 (k 3 a₁)) (h₅ : r 5 (k 4 a₂)) (h₆ : r 5 (h a₁ a₂ a₃)) : q a₂ := by counted grind
example (h₁ : q (g a₁)) (h₂ : r 5 (h a₁ a₂ a₁)) (h₃ : r 5 (k four a₁)) (h₄ : r 5 (k n a₂)) : q a₂ := by counted grind
example (h₁ : q (g a₁)) (h₂ : r 5 (h a₁ a₂ a₁)) (h₃ : r 5 (k n a₁)) (h₄ : n = 4) : q a₂ := by counted grind

-- offsets
axiom off₁ : ∀ x y n, q (g x) → q (k (n + 1) x) → q (k n y) → q y
grind_pattern off₁ => g x, k (n + 1) x, k n y
example (h₁ : q (g a₁)) (h₂ : q (k (i + 1) a₁)) (h₃ : q (k i a₂)) (h₄ : q (k 0 a₃)) (h₅ : q (k (j + 2) a₄)) : q a₂ := by counted grind
example (h₁ : q (g a₁)) (h₂ : q (k 7 a₁)) (h₃ : q (k 6 a₂)) (h₄ : q (k 0 a₁)) (h₅ : q (k (j + 2) a₄)) : q a₂ := by counted grind
example (h₁ : q (g a₁)) (h₂ : q (k (i + 3) a₁)) (h₃ : q (k (i + 2) a₂)) (h₄ : q (k i a₁)) : q a₂ := by counted grind

-- more and fewer arguments than the pattern
axiom more : ∀ x y, q (g x) → (∀ z, q (fn x y z)) → q y
grind_pattern more => g x, fn x y
axiom ap : (A → A) → Prop
axiom fewer : ∀ x y, q (g x) → ap (fn x y) → q y
grind_pattern fewer => g x, fn x y
example (h₁ : q (g a₁)) (h₂ : q (fn a₁ a₂ a₃)) (h₃ : q (fn a₃ a₂ a₁)) (h₄ : q (fn a₂ a₁ a₁)) (h₅ : ∀ z, q (fn a₁ a₂ z)) : q a₂ := by counted grind
example (h₁ : q (g a₁)) (h₂ : ap (fn a₁ a₂)) (h₃ : ap (fn a₃ a₄)) (h₄ : q (fn a₁ a₄ a₂)) : q a₂ := by counted grind
example (h₁ : q (g a₁)) (h₂ : ap (fn a₃ a₂)) (h₃ : fn a₂ = fn a₁) (h₄ : q (fn a₁ a₄ a₂)) (h₅ : a₃ = a₁) : q a₂ := by counted grind

-- one variable twice in one pattern, and in three patterns
axiom twice : ∀ x y, q (g x) → q (h x y y) → q y
grind_pattern twice => g x, h x y y
example (h₁ : q (g a₁)) (h₂ : q (h a₁ a₂ a₂)) (h₃ : q (h a₁ a₂ a₃)) (h₄ : q (h a₂ a₃ a₃)) : q a₂ := by counted grind
example (h₁ : q (g a₁)) (h₂ : q (h a₁ a₂ b₂)) (h₃ : q (h a₂ a₃ a₃)) (h₄ : a₂ = b₂) : q a₂ := by counted grind
axiom three : ∀ x y z, p x y → q (f y z) → q (f z x) → q z
grind_pattern three => p x y, f y z, f z x
example (h₁ : p a₁ a₂) (h₂ : q (f a₂ a₃)) (h₃ : q (f a₃ a₁)) (h₄ : q (f a₃ a₂)) (h₅ : q (f a₁ a₂)) (h₆ : p a₂ a₁) : q a₃ := by counted grind

-- `match` equations: generalized patterns, whose equations of several patterns bind what the first ones found
def pick : Option A → Option A → Nat → Nat
  | some _, none, n + 1 => n
  | none, some _, 0 => 1
  | _, _, n => n
example (o₁ o₂ : Option A) (h₁ : o₁ = some a) (h₂ : o₂ = none) (h₃ : n = m + 1) : pick o₁ o₂ n = m := by counted grind [pick]
example (o₁ o₂ : Option A) (h₁ : o₁ = none) (h₂ : o₂ = some a) (h₃ : n = 0) : pick o₁ o₂ n = 1 := by counted grind [pick]

-- in several rounds, with diagnostics, and with a limit
example (h₁ : p a₁ a₂) (h₂ : p a₂ a₃) (h₃ : p a₃ a₄) (h₄ : p a₄ b₁) (h₅ : p b₁ b₂) (h₆ : p b₂ b₃) (h₇ : p b₃ b₄) : p a₁ b₄ := by counted grind (gen := 3)
example (h₁ : p a₁ a₂) (h₂ : p a₂ a₃) (h₃ : p a₃ a₄) (h₄ : p a₄ b₁) (h₅ : p b₁ b₂) : p a₁ b₂ := by counted grind (instances := 4)
set_option diagnostics true in
set_option diagnostics.threshold 0 in
example (h₁ : p a₁ a₂) (h₂ : p a₂ a₃) (h₃ : q (g a₁)) (h₄ : q (h a₁ c' b)) : p a₁ a₃ ∧ q b := by counted grind
example (h₁ : p a₁ a₂) (h₂ : p a₂ a₃) (h₃ : p a₃ a₄) (h₄ : p b₁ b₂) : p a₁ a₄ := by counted grind?
end Candidates
