/-! The unnecessary-`<;>` linter (its linter object and run body) against Lean: `tac1 <;> tac2`
where `tac1` leaves one goal is flagged (at the `<;>`), a split into two goals is not, nested
uses are flagged each, and the option off keeps it quiet. -/

set_option linter.extra.unnecessarySeqFocus true

example : True ∧ True := by
  constructor <;> trivial

example (p : Prop) (h : p) : p ∧ True := by
  refine ⟨?_, trivial⟩ <;> exact h

example (n : Nat) : n + 0 = n := by
  induction n <;> simp

example : True := by
  skip <;> trivial

example : True := by
  (skip <;> skip) <;> trivial

set_option linter.extra.unnecessarySeqFocus false in
example : True := by
  skip <;> trivial
