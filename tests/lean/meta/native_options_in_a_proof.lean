/-!
spec 027 FR43: `set_option … in` inside a proof. Meta's caches keep what they found before the
option changed, and after it changed back: the types of `b` and `c` are those `a`'s left, of the term
itself or of a part of it. `h 0` has type `F 0` with smart unfolding, a projection of a recursor
without. The output is reference Lean's.
-/

def F : Nat → Type
  | 0 => Nat
  | n + 1 => Nat → F n
axiom h : F 1

example : True := by
  have a := h 0
  set_option smartUnfolding false in have b := h 0
  set_option smartUnfolding false in have c := fun _ : Nat => h 0
  trace_state
  trivial

example : True := by
  set_option smartUnfolding false in have a := h 0
  have b := h 0
  have c := fun _ : Nat => h 0
  trace_state
  trivial

example : True := by
  have a := fun _ : Nat => h 0
  set_option smartUnfolding false in have b := h 0
  trace_state
  trivial

example : True := by
  set_option smartUnfolding false in have a := fun _ : Nat => h 0
  have b := h 0
  trace_state
  trivial
