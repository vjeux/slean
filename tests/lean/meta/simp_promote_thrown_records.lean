/-!
spec 027 FR27: a native `simp` run that throws (here `maxRecDepth`) leaves in Lean's state what it
recorded before the exception, as Lean's `StateRefT` keeps it: the theorems it used, which
`checkLoops` lists after the exception it catches ("Possibly caused by"), and its diagnostics,
which `Simp.main`'s `reportDiag` prints before the nested error.
-/

opaque a : Nat
axiom aa : a = id a

/--
warning: Possibly looping simp theorem: `aa`

Note: Possibly caused by: `id`

Hint: You can disable a simp theorem from the default simp set by passing `- theoremName` to `simp`.
---
error: Tactic `simp` failed with a nested error:
maximum recursion depth has been reached
use `set_option maxRecDepth <num>` to increase limit
use `set_option diagnostics true` to get diagnostic information
-/
#guard_msgs in
example : id a = 23 := by simp -failIfUnchanged only [aa, id]

def loopy : Nat → Nat → Nat
  | 0,   y   => y+1
  | x+1, 0   => loopy x 1
  | x+1, y+1 => loopy x (loopy (x+1) y)

/--
trace: [simp] Diagnostics
  [simp] used theorems (max: 1193, num: 3):
    [simp] loopy.eq_3 ↦ 1193
    [simp] Nat.reduceAdd (builtin simproc) ↦ 508
    [simp] loopy.eq_1 ↦ 508
  [simp] tried theorems (max: 1705, num: 2):
    [simp] loopy.eq_3 ↦ 1705, succeeded: 1193
    [simp] loopy.eq_1 ↦ 508, succeeded: 508
  use `set_option diagnostics.threshold <num>` to control threshold for reporting counters
---
error: Tactic `simp` failed with a nested error:
maximum recursion depth has been reached
use `set_option maxRecDepth <num>` to increase limit
use `set_option diagnostics true` to get diagnostic information
-/
#guard_msgs in
example : loopy 4 4 = x := by
  set_option diagnostics true in
  simp [loopy.eq_2, loopy.eq_1, loopy.eq_3]
