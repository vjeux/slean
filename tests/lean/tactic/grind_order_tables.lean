/-! The order solver's distance and proof tables (`Struct.sources`, `targets` and `proofs`), kept by
slean as maps that list their entries in Lean's `AssocList` order: the paths found, the equalities
and contradictions propagated, and the proofs built from them, on chains of bounds whose weights are
beyond Lean's small integers. -/

-- spec 001 FR1: slean's output is Lean v4.37.0's.

set_option linter.unusedVariables false

example (a b c d : Int) (h₁ : a < b) (h₂ : b ≤ c + 4294967296) (h₃ : c < d - 4294967296)
    (h₄ : d ≤ a) : False := by
  grind

example (a b c : Int) (h₁ : a ≤ b) (h₂ : b ≤ c) (h₃ : c ≤ a) : a = c ∧ b = a := by
  grind

example (x y z w : Int) (h₁ : x + 3000000000 ≤ y) (h₂ : y + 3000000000 ≤ z)
    (h₃ : z ≤ w - 3000000000) (h₄ : w ≤ x + 9000000000) : w = x + 9000000000 := by
  grind

example (x : Nat → Int) (h₀ : x 0 < x 1) (h₁ : x 1 < x 2) (h₂ : x 2 < x 3) (h₃ : x 3 < x 4)
    (h₄ : x 4 < x 5) (h₅ : x 5 ≤ x 0 + 5) : x 3 = x 0 + 3 := by
  grind

/--
error: `grind` failed
case grind
a b c d e : Int
h₁ : a < b
h₂ : b < c + 2147483648
h₃ : c ≤ d
h₄ : d < e
h₅ : e ≤ a + 4294967296
h₆ : b ≤ d
⊢ False
[grind] Goal diagnostics
  [facts] Asserted facts
    [prop] a + -1 * b + 1 ≤ 0
    [prop] b + -1 * c + -2147483647 ≤ 0
    [prop] c + -1 * d ≤ 0
    [prop] d + -1 * e + 1 ≤ 0
    [prop] -1 * a + e + -4294967296 ≤ 0
    [prop] b + -1 * d ≤ 0
  [eqc] True propositions
    [prop] b + -1 * d ≤ 0
    [prop] c + -1 * d ≤ 0
    [prop] a + -1 * b + 1 ≤ 0
    [prop] b + -1 * c + -2147483647 ≤ 0
    [prop] d + -1 * e + 1 ≤ 0
    [prop] -1 * a + e + -4294967296 ≤ 0
  [cutsat] Assignment satisfying linear constraints
    [assign] a := -1
    [assign] b := 0
    [assign] c := -2147483647
    [assign] d := 0
    [assign] e := 1
-/
-- A consistent set of bounds: `grind` fails, and its `+verbose` report shows what the solver
-- derived.
#guard_msgs in
example (a b c d e : Int) (h₁ : a < b) (h₂ : b < c + 2147483648) (h₃ : c ≤ d) (h₄ : d < e)
    (h₅ : e ≤ a + 4294967296) (h₆ : b ≤ d) : False := by
  grind +verbose

-- Many bounds through the same nodes, as in C verification contexts.
example (x₀ x₁ x₂ x₃ x₄ x₅ : Int) (h₀ : x₀ < 4294967296) (h₁ : x₁ < 4294967296)
    (h₂ : x₂ < 4294967296) (h₃ : x₃ < 4294967296) (h₄ : x₄ < 4294967296) (h₅ : x₅ < 4294967296)
    (l₀ : 0 ≤ x₀) (l₁ : 0 ≤ x₁) (l₂ : 0 ≤ x₂) (l₃ : 0 ≤ x₃) (l₄ : 0 ≤ x₄) (l₅ : 0 ≤ x₅)
    (o₁ : x₀ ≤ x₁) (o₂ : x₁ ≤ x₂) (o₃ : x₂ ≤ x₃) (o₄ : x₃ ≤ x₄) (o₅ : x₄ ≤ x₅)
    (o₆ : x₅ < x₀ + 1) : x₃ = x₀ := by
  grind

example (p q r s : Int) (h₁ : p ≤ q) (h₂ : q ≤ r) (h₃ : r ≤ s) (h₄ : s ≤ p) (h₅ : p ≠ r) :
    False := by
  grind

-- Orders the order solver alone decides.
example [LE α] [LT α] [Std.LawfulOrderLT α] [Std.IsLinearOrder α] (a b c d : α) (h₁ : a < b)
    (h₂ : b ≤ c) (h₃ : c < d) (h₄ : d ≤ a) : False := by
  grind

example [LE α] [Std.IsPartialOrder α] (a b c d : α) (h₁ : a ≤ b) (h₂ : b ≤ c) (h₃ : c ≤ d)
    (h₄ : d ≤ a) : a = c ∧ b = d := by
  grind

/--
error: `grind` failed
case grind
α : Type u_1
inst : LE α
inst_1 : LT α
inst_2 : Std.LawfulOrderLT α
inst_3 : Std.IsPreorder α
a b c d : α
h₁ : a ≤ b
h₂ : b < c
h₃ : c ≤ d
h : ¬d ≤ a
⊢ False
[grind] Goal diagnostics
  [facts] Asserted facts
    [prop] Std.LawfulOrderLT α
    [prop] Std.IsPreorder α
    [prop] a ≤ b
    [prop] b < c
    [prop] c ≤ d
    [prop] ¬d ≤ a
  [eqc] True propositions
    [prop] Std.IsPreorder α
    [prop] Std.LawfulOrderLT α
    [prop] a ≤ b
    [prop] c ≤ d
    [prop] b < c
  [eqc] False propositions
    [prop] d ≤ a
-/
-- Not a theorem in a preorder: `grind` fails.
#guard_msgs in
example [LE α] [LT α] [Std.LawfulOrderLT α] [Std.IsPreorder α] (a b c d : α) (h₁ : a ≤ b)
    (h₂ : b < c) (h₃ : c ≤ d) : d ≤ a := by
  grind +verbose
