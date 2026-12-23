-- min-lean: 4.35.0 (`Std.Tactic.BVDecide.LRAT.Internal` is new there)
module
import all Std.Tactic.BVDecide.LRAT.Checker
import all Std.Tactic.BVDecide.LRAT.Internal.Checker
import all Std.Tactic.BVDecide.LRAT.Internal.Empty
import all Std.Tactic.BVDecide.LRAT.Internal.Rup
import all Std.Tactic.BVDecide.LRAT.Internal.Basic
import all Std.Tactic.BVDecide.LRAT.Internal.Assignment
import all Std.Sat.CNF.Basic
import Std.Tactic.BVDecide
open Std.Tactic.BVDecide Std.Sat LRAT.Internal

/-! `bv_decide`'s proof checker says that `a` and `¬a` have no model, whatever number the atom `a` has: the kernel
proves it (`always`). So compiled code that answers `false` for a number it cannot hold proves `False`, though it
only meant to refuse the proof: `native_decide` proves things of a `false` too. Stock Lean computes `true`. -/

def two (a : Nat) : CNF Nat :=
  { clauses := #[CNF.Clause.ofLiterals [(a, true)], CNF.Clause.ofLiterals [(a, false)]] }
def refuted : Array LRAT.IntAction := #[.addEmpty 3 #[1, 2]]

theorem over {m : Type → Type} [Monad m] {β} (c : CNF.Clause Nat) (init : β)
    (g : Literal Nat → β → m (ForInStep β)) : forIn c init g = forIn c.literals init g := by
  exact CNF.Clause.forIn'_eq_forIn'_literals (m := m) (c := c) (init := init) (f := fun l _ b => g l b)

theorem always (a : Nat) : LRAT.check refuted (two a) = true := by
  have none : Assignment.ofClause .empty = some .empty := by
    unfold Assignment.ofClause
    simp [over]
  unfold LRAT.check LRAT.Internal.check LRAT.Internal.check.go
  simp only [refuted]
  unfold State.checkEmpty State.checkRup State.checkPropagate State.propagateHints
  simp [none, over, two, State.ofCNF, State.get?]
  rfl

theorem small : LRAT.check refuted (two 5) = true := by native_decide
theorem past_31_bits : LRAT.check refuted (two (2 ^ 31)) = false := by native_decide
theorem past_64_bits : LRAT.check refuted (two (2 ^ 64)) = false := by native_decide
theorem boom : False := by
  have := (always (2 ^ 31)).symm.trans past_31_bits
  exact absurd this (by decide)
#print axioms always
#print axioms boom
