import Lean

/-! Accepted examples from the manuscript. Compare the reported diagnostic counts with the stock compiler. -/
set_option diagnostics true
set_option diagnostics.threshold 0

theorem two : 1 + 1 = 2 := rfl
set_option pp.all true in
#print two

theorem small_squares : ∀ n, n < 10 → n * n < 100 := by decide
set_option pp.all false in
#print small_squares

universe u
#check @List.map
#eval @List.map Nat String toString [1, 2]
