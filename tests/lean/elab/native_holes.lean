/-!
Native-arena elaboration (spec 027 FR28): `?_` holes elaborate as synthetic opaque metavariables
that `refine` makes new goals, in order, and a `_` hole a native elaboration leaves unassigned is
reported as Lean's elaborator reports it (its error context, its parameter's name).
-/

def wrap (n : Nat) : Nat := n

example (p q r : Prop) (hp : p) (hq : q) (hr : r) : p ∧ (q ∧ r) := by
  refine ⟨id (id hp), ?_⟩
  refine And.intro (id (id ?_)) ?_
  · exact hq
  · exact hr

example (a b : Nat) (h : a = b) : wrap (wrap a) = wrap (wrap b) := by
  refine congrArg wrap (congrArg wrap ?_)
  exact h

example (p q : Prop) (hq : q) : p ∧ q := by
  refine ⟨id (id _), hq⟩
