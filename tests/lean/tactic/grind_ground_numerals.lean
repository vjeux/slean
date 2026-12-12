/-! E-matching ground numeral patterns against other numerals: `matchGroundPattern` skips `isDefEq`
when both classes have distinct interpreted roots (upstream's lean4#16989), except when a trace
option is set, where `isDefEq` runs as in v4.36.0 and its trace nodes stay the same. -/

-- spec 001 FR1: slean's output is Lean v4.36.0's.

set_option linter.unusedVariables false in
example (f : Int → Int → Int) (c₀ c₁ x₀ x₁ : Int)
    (hb₀ : ∀ v : Int, 1 ≤ v → v < 16 → f c₀ v = 0)
    (hb₁ : ∀ v : Int, 1 ≤ v → v < 16 → f c₁ v = 0)
    (hr₀ : x₀ < 4294967296)
    (hr₁ : x₁ < 4294967296) : True := by
  fail_if_success have : False := by grind
  trivial

example (f : Int → Int) (h : ∀ v, 3 ≤ v → f v = 7) (x : Int) (hx : 5 ≤ x) : f x = 7 := by
  grind

example (g : Nat → Nat) (h : ∀ n, g (n + 2) = g n + 1) : g 6 = g 0 + 3 := by
  grind

-- With a trace option set, `isDefEq` runs on distinct numerals as in v4.36.0.
set_option trace.Meta.isDefEq true in
set_option linter.unusedVariables false in
example (f : Int → Int → Int) (c x : Int) (hb : ∀ v : Int, 1 ≤ v → v < 3 → f c v = 0)
    (hr : x < 7) : True := by
  fail_if_success have : False := by grind
  trivial
