import Lean
-- Number 33 (Dec 22 2026): a derived `default` as compiled code reads it is the one its definition has. slean's were
-- written by hand for two types that v4.36.0 no longer has, for one whose field has a default value here, and with
-- v4.36.0's fields for one that has a field less here (its Booleans were read a word too early).
open Lean Meta Grind Arith Cutsat

theorem interval : (default : SymbolicIntInterval).isFinite = true := rfl
theorem interval' : (default : SymbolicIntInterval).isFinite = false := by native_decide
theorem no1 : False := by have h := interval; rw [interval'] at h; cases h

theorem info : (default : ToIntInfo).range.isFinite = true := rfl
theorem info' : (default : ToIntInfo).range.isFinite = false := by native_decide
theorem no2 : False := by have h := info; rw [info'] at h; cases h

abbrev Spec := Lean.Elab.Tactic.Do.Internal.SpecAttr.SpecTheorem
theorem spec : (default : Spec).priority = 1000 := rfl
theorem spec' : (default : Spec).priority = 0 := by native_decide
theorem no3 : False := by have h := spec; rw [spec'] at h; cases h

def isClass (i : Inhabited Lean.Elab.Command.InductiveElabStep1) : Bool := i.default.view.isClass
theorem step : isClass Lean.Elab.Command.instInhabitedInductiveElabStep1 = false := rfl
theorem step' : isClass Lean.Elab.Command.instInhabitedInductiveElabStep1 = true := by native_decide
theorem no4 : False := by have h := step; rw [step'] at h; cases h

#print axioms no1
#print axioms no2
#print axioms no3
#print axioms no4
