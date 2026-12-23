/-!
A `simp` whose rewrite reaches the maximum recursion depth in a definitional unfolding: Lean's
maximum recursion depth error, as Meta's run throws it, where the native `simp` reported its own
internal error ("isDefEq: too deep") when it declined (spec 027 FR27).
-/
@[reducible] def h : Nat → Nat
  | 0 => 0
  | n + 1 => h n

def g (n : Nat) : Nat := n + 1

theorem g0 : g 0 = 1 := rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 100 in
example : g (h 200000) = 1 := by
  simp only [g0]
