/-!
spec 027 FR26: `cutsat` tries as many cases as a coefficient is big, where two bounds of a variable leave no integer between them. Each
goes on with the list of the cases that were refuted, and the last one's proof has all of them. First what the search does, step by
step: each case with those before it, and the last one, which hangs on none.
(Lean 4.37.0 has the solver order such a variable first, and stops after 10,000 steps; both are lifted here.)
-/
open Lean Grind Std

set_option trace.grind.debug.lia.search.backtrack true in
example (x y : Int) : 9*x + 3 ≤ 10*y → 10*y ≤ 9*x + 9 → 0 ≤ x → x ≤ 3 → y ≥ 1 → y ≤ 2 → False := by
  grind (liaReorderCases := 1000000000) (liaSteps := 1000000000)

/-! `linarith`'s stack of cases, which are disequalities, is used in the same way. -/
section
variable {α : Type} [LE α] [LT α] [LawfulOrderLT α] [IsLinearOrder α] [Field α] [OrderedRing α]

set_option trace.grind.debug.linarith.search.backtrack true in
example (a b : α) : 2*a + b ≠ 3 → a + 2*b ≠ 3 → a ≠ b → 2*a + b ≤ 3 → a + 2*b ≤ 3 → a + b ≥ 2 → False := by
  grind (liaReorderCases := 1000000000) (liaSteps := 1000000000)

set_option trace.grind.debug.linarith.search.backtrack true in
example (a b c d : α) : a ≠ b → b ≠ c → a ≠ c → a ≤ b → b ≤ c → c ≤ a + d → d ≤ 0 → False := by
  grind (liaReorderCases := 1000000000) (liaSteps := 1000000000)
end

/-!
Many cases. When the list was copied at each step, the second goal here, which official Lean stops at its limit after a second, took
more than two minutes.
-/
set_option maxRecDepth 100000 in
example (x y : Int) : 9000*x + 3 ≤ 9001*y → 9001*y ≤ 9000*x + 9 → 0 ≤ x → x ≤ 3 → y ≥ 1 → y ≤ 2 → False := by
  grind (liaReorderCases := 1000000000) (liaSteps := 1000000000)

set_option maxHeartbeats 20000 in
example (x y : Int) : 100000000*x + 3 ≤ 100000001*y → 100000001*y ≤ 100000000*x + 9 → 0 ≤ x → x ≤ 3 → y ≥ 1 → y ≤ 2 → False := by
  grind (liaReorderCases := 1000000000) (liaSteps := 1000000000)
