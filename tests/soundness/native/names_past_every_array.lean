import Lean
open Lean

/-! spec 002 FR35: 2^64 names are more than memory holds, and the process ends as in Lean. slean up to 1.12.0 read the number as 0
and gave no name, where a proof has 2^64 of them. -/

elab "numberNames" : term => return mkConst (mkPrivateNameCore `Lean.Elab.PreDefinition.PartialFixpoint.Induction `Lean.Elab.PartialFixpoint.numberNames)
def n : Nat := (numberNames (2 ^ 64) "x" : Array Name).size

theorem zero : n = 0 := by native_decide
theorem is : n = 2 ^ 64 := Array.size_ofFn
theorem no : False := by have h := zero; rw [is] at h; exact absurd h (by decide)
#print axioms no
