/-!
spec 027 FR26: `cutsat` tries as many cases as a coefficient is big, where two bounds of a variable leave no integer between them. Each
goes on with the list of the cases that were refuted, and the last one's proof has all of them. First what the search does, step by
step: each case with those before it, and the last one, which hangs on none.
-/
open Lean Grind Std

set_option trace.grind.debug.lia.search.backtrack true in
example (x y : Int) : 6*x + 60*y = 12 → 4*x - 2*y ≥ 1 → 5*x + 10*y ≤ 7 → x ≥ 0 → x ≤ 4 → 8*x - 5*y ≥ -3 → False := by
  grind

/-! `linarith`'s stack of cases, which are disequalities, is used in the same way. -/
section
variable {α : Type} [LE α] [LT α] [LawfulOrderLT α] [IsLinearOrder α] [Field α] [OrderedRing α]

set_option trace.grind.debug.linarith.search.backtrack true in
example (a b : α) : 2*a + b ≠ 3 → a + 2*b ≠ 3 → a ≠ b → 2*a + b ≤ 3 → a + 2*b ≤ 3 → a + b ≥ 2 → False := by
  grind

set_option trace.grind.debug.linarith.search.backtrack true in
example (a b c d : α) : a ≠ b → b ≠ c → a ≠ c → a ≤ b → b ≤ c → c ≤ a + d → d ≤ 0 → False := by
  grind
end

/-!
Many cases. When the list was copied at each step, the second goal here, which official Lean stops at its limit after a second, took
more than two minutes.
-/
set_option maxRecDepth 100000 in
example (x y : Int) : 6*x + 16000*y = 12 → 4*x - 2*y ≥ 1 → 5*x + 10*y ≤ 7 → x ≥ 0 → x ≤ 4 → 8*x - 5*y ≥ -3 → False := by
  grind

set_option maxHeartbeats 20000 in
example (x y : Int) : 6*x + 100000000*y = 12 → 4*x - 2*y ≥ 1 → 5*x + 10*y ≤ 7 → x ≥ 0 → x ≤ 4 → 8*x - 5*y ≥ -3 → False := by
  grind
