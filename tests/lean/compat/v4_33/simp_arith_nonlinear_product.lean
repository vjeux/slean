/-!
spec 036 FR5 Layer 2 (v4.33): v4.34 made `isLinearTerm?` take a product only when a factor is a
numeral (Lean/Meta/Tactic/Simp/Arith/Util.lean). Up to v4.33 any product of a supported type is a
linear term, so `simp +arith` hands `x * (y * 2)` to the linear normalizer, which leaves it as an
atom, and makes no progress on these goals; from v4.34 the product is skipped, its factors are
normalized, and the goals close. Byte-identical against stock v4.33.1, and against stock v4.34.1
and v4.36.0.
-/

example (x y : Nat) : x * (y * 2) = x * (2 * y) := by simp +arith
example (x y : Nat) : x * (y + y) = x * (2 * y) := by simp +arith
example (x y : Int) : x * (y + y) = x * (2 * y) := by simp +arith
