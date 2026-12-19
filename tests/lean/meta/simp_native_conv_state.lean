/-!
spec 027 FR27: `conv in pat`'s `pre` makes a goal for each occurrence and records it in its state
(an `IO.Ref` in Lean's source). At the call's own local context the engine takes the closure's
answer, the goals it made declared to the engine as Lean's metavariables; under the engine's
binders it declines, and puts back what the closure changed before Meta runs the call again, or
the conv replaces the goal with one that no longer exists ("unknown metavariable").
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

example (f : Nat → Nat) (h : ∀ x, f x = x) : (fun x => f x + 0) = fun x => x := by
  conv in f _ => rw [h]
  rfl

example (f : Nat → Nat) (h : ∀ x, f x = x) (a : Nat) : (fun x => f x + a) = fun x => x + a := by
  conv in f _ => rw [h]

example (f : Nat → Nat) (h : ∀ x, f x = x) : ∀ x, f x = x := by
  conv in f _ => rw [h]
  intro
  rfl
