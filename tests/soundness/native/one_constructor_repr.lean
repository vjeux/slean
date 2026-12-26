-- spec 002 FR17: the derived `Repr` of an inductive of one constructor is the constructor applied. Shown as a
-- structure, `{ w := … }`, `native_decide` says what the kernel refutes.
import Lean
open Lean Meta.Tactic.BVDecide.Normalize

def firstText : Format → String
  | .text s => s
  | .group f _ | .nest _ f | .append f _ | .tag _ f => firstText f
  | _ => ""

theorem by_running : firstText (repr (Op.mul (.bvar 0))) = "{ " := by native_decide
theorem by_kernel : firstText (repr (Op.mul (.bvar 0))) ≠ "{ " := by decide +kernel
theorem boom : False := by_kernel by_running
#print axioms boom
