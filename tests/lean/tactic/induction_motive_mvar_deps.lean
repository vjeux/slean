/-!
`MVarId.induction` (Lean/Meta/Tactic/Induction.lean, `mkRecursorAppPrefix`) abstracts the major
premise out of the target with `Expr.abstractM`. That is `MetavarContext.abstractRange`, whose
`elimMVarDeps` replaces a metavariable whose local context contains the major premise with a fresh
metavariable applied to it (`?m.15 0` below). A plain `Expr.abstract` leaves the old metavariable
in place. The Rust port did that, and the theorem bodies in some Mathlib modules' .olean.private
differed (Order.Atoms, AlgebraicGeometry.Gluing, ...). `cases` goes through the same motive.

spec 001 FR1: same messages.
-/

example (n : Nat) : ∃ m, m = n := by
  apply Exists.intro
  induction n
  trace_state
  all_goals sorry

example (p q : Prop) (h : p ∧ q) : ∃ r : Prop, r := by
  apply Exists.intro
  cases h
  trace_state
  all_goals sorry
