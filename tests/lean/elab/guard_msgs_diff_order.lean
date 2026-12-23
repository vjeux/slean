import Lean
open Lean Elab Command

/-!
spec 023 FR92: a failing `#guard_msgs` shows Lean's diff of its docstring and the messages, the
longest common subsequence `Lean.Diff.lcs` picks among equally rare lines being the first in its
histogram's `toList` (`Std.HashMap`'s `foldRev` consing each entry: the map's fold order). Each
docstring below differs from its message by lines swapped or moved, so the diff depends on that
order.
-/

/--
error: a

  B
c
-/
#guard_msgs in
run_cmd logError "a\n  B\n\nc"

/--
error: Tactic failed: x

  Bool → Bool
Explanation: y
-/
#guard_msgs in
run_cmd logError "Tactic failed: x\n  Bool → Bool\n\nExplanation: y"

/--
error: start
first
second
end
-/
#guard_msgs in
run_cmd logError "start\nsecond\nfirst\nend"

/--
error: one
two
three
four
-/
#guard_msgs in
run_cmd logError "four\none\ntwo\nthree"

/--
error: p
q
r
s
t
-/
#guard_msgs in
run_cmd logError "t\ns\nr\nq\np"

/--
error: x
x
y
y
-/
#guard_msgs in
run_cmd logError "y\nx\ny\nx"
