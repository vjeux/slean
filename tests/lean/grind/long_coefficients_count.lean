import Lean
/-!
spec 027 FR82, spec 001 FR5: `grind`'s ring solver stops at the limit of heartbeats where official Lean stops: in a basis whose coefficients get longer and
longer, and in a large power. Each coefficient that has no room in a pointer is an object in Lean, and each term and each power of a monomial a cell. slean has
them in blocks, so it counts them by itself. Without the first count the system below came to its end at 8.5 million of the 14 million heartbeats that official Lean
takes; without the second, `(a + b + c + d + e + f) ^ 9` took 51,000 instead of 321,000.

What's printed is that the limit stopped it, not in which function: the count varies a little from run to run, in official Lean by some 150 heartbeats and in slean by
some 70, and near a limit the error names another function then.
-/
open Lean Elab Tactic in
/-- `t`, and whether the limit of heartbeats stopped it. -/
elab "stops " t:tactic : tactic => do
  let s ← saveState
  tryCatchRuntimeEx (evalTactic t) fun ex => do
    unless ex.isMaxHeartbeat do throw ex
    withCurrHeartbeats do
      s.restore
      logInfo "stopped at the limit of heartbeats"
      admitGoal (← getMainGoal)
set_option maxRecDepth 100000
variable {α : Type} [Lean.Grind.CommRing α]

set_option maxHeartbeats 9500 in
example (x y z : α) (h0 : 4 * z + 9 * x = 4) (h1 : 8 * x * z + 3 = 9 * z + 9) (h2 : 2 * z + 7 * x * z + 6 * x = 8 * x + 4) : x = y := by
  stops grind (ringSteps := 10000)

set_option maxHeartbeats 230 in
example (a b c d e f : α) : (a + b + c + d + e + f) ^ 9 = (f + e + d + c + b + a) ^ 9 := by
  grind

-- (a smaller one is proved under that limit)
set_option maxHeartbeats 230 in
example (a b c d : α) : (a + b + c + d) ^ 3 = (d + c + b + a) ^ 3 := by
  grind
