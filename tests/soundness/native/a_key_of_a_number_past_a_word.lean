import Lean
open Lean Meta

/-! spec 002 FR35: a number's hash in a key of `LazyDiscrTree` is that of its literal, past 2^64 too. Lean 4.37 hashes all of such a
number's words; slean up to 1.12.0 had the rule of the versions before in this one place, where the lowest word counts alone. -/
def number : Literal := .natVal (2 ^ 64 + 1)
def ofKey : UInt64 := hash (LazyDiscrTree.Key.lit number)
def byHand : UInt64 := mixHash 1879 (hash number)

theorem same : ofKey = byHand := by rfl
theorem other : (ofKey == byHand) = false := by native_decide
theorem no : False := by have h := other; rw [same] at h; simp at h
#print axioms no
