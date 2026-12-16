/-!
spec 036 FR5 (Layer 2): Lean v4.35 single-quoted `conv` / `show` tactic error messages
(`'pattern'`, `'show'`, `'fun'`, `'arg 0'`, `'congr'`).
-/

/--
error: 'show' tactic failed, pattern
  2 = 2
is not definitionally equal to target
  1 = 1
-/
#guard_msgs in
example : 1 = 1 := by
  show 2 = 2

/--
error: 'pattern' conv tactic failed, pattern was not found
  fun x_0 x_1 => 2
-/
#guard_msgs in
example : 1 = 1 := by
  conv => pattern 2
