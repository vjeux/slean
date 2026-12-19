/-!
spec 027 FR27: a native `simp` run that hands terms to a tactic's closures and then declines
puts back what those closures changed before Meta runs the call again: `conv in pat`'s `pre`
records each new goal in its state (an `IO.Ref` in Lean's source), and a run declining on the
goals it made must not leave them there, or the conv replaces the goal with one that no longer
exists ("unknown metavariable").
-/

example (a b : Nat) (h : b + a = 5) : a + b = 5 := by
  conv in _ + _ => rw [Nat.add_comm]
  exact h

example (f : Nat → Nat) (a b : Nat) (h : f (b + a) = 5) : f (a + b) = 5 := by
  conv in a + _ => rw [Nat.add_comm]
  exact h

example (a b c : Nat) (h : c * (b + a) = a * (b + a)) : c * (a + b) = a * (a + b) := by
  conv in a + b => rw [Nat.add_comm]
  conv in a + b => rw [Nat.add_comm]
  exact h
