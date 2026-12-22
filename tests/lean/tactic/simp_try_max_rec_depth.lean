/-!
`withInstancesTypeCheckNote` must not add its note to a runtime exception: `try` would then catch
the `maxRecDepth` error of a looping `simp` instead of letting it through (Lean's tests/elab/7811.lean).
spec 001 FR1.
-/

/--
warning: Possibly looping simp theorem: `← Nat.add_zero 1`

Hint: You can disable a simp theorem from the default simp set by passing `- theoremName` to `simp`.
---
error: Tactic `simp` failed with a nested error:
maximum recursion depth has been reached
use `set_option maxRecDepth <num>` to increase limit
use `set_option diagnostics true` to get diagnostic information
-/
#guard_msgs in
set_option maxRecDepth 200 in
example : 1 = sorry := by
  try simp [← Nat.add_zero 1]
