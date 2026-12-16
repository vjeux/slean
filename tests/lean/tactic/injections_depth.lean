/-!
spec 022 FR14: `injections` (`Lean/Meta/Tactic/Injection.lean`, `injections.go`) catches a failure
anywhere in the descent into a hypothesis's new equalities, `recursion depth exceeded` at its
maximum depth (5) included: it rolls back that hypothesis and goes on with the next one, and the
tactic's `tryAssumption` then closes the goal. slean caught only the `injection` step itself, so
the depth error escaped and `injections` failed.
-/

-- The descent into `h` exceeds the depth; `injections` goes on, then `h2` closes the goal.
example (a b : Nat) (h : [[[[[[a]]]]]] = [[[[[[b]]]]]]) (h2 : a = b) : a = b := by
  injections

-- No other hypothesis: `injections` leaves the goal as it was.
example (a b : Nat) (h : [[[[[[a]]]]]] = [[[[[[b]]]]]]) : True := by
  injections
  trivial

-- Within the depth, the new equalities are introduced as before.
example (a b : Nat) (h : [[a]] = [[b]]) : a = b := by
  injections
