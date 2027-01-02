-- lsp-edits: module HandsOnOnTheSpot
-- spec 043 FR21, FR39: `Elab.async` is off from the middle of the file on: the stateful linters of the commands there run as a step of their commands, and what they hand on is there at once.
import Lean
open Lean Elab Command
initialize
  let _ ← registerStatefulLinter (σ := Nat) (τ := Unit) 0 (post := fun stx n _ _ _ => do
    if stx.isOfKind ``Parser.Command.check then logInfoAt stx m!"{n} by now"
    return if stx.isOfKind ``Parser.Command.declaration then n + 1 else n)
-- lsp-edits: first version
import HandsOnOnTheSpot
theorem a : 1 = 1 := rfl
theorem b : 2 = 2 := rfl
set_option Elab.async false
theorem c : a = a := rfl
#check c
theorem d : b = b := rfl
set_option Elab.async true
theorem e : d = d := rfl
#check d
-- lsp-edits: next version
import HandsOnOnTheSpot
theorem a : 1 = 1 := by rfl
theorem b : 2 = 2 := rfl
set_option Elab.async false
theorem c : a = a := rfl
#check c
theorem d : b = b := rfl
set_option Elab.async true
theorem e : d = d := rfl
#check d
-- lsp-edits: next version
import HandsOnOnTheSpot
theorem a : 1 = 1 := by rfl
theorem a_too : 1 = 1 := by rfl
theorem b : 2 = 2 := rfl
set_option Elab.async false
theorem c : a = a := rfl
#check c
theorem d : b = b := rfl
set_option Elab.async true
theorem e : d = d := rfl
#check d
-- lsp-edits: next version
import HandsOnOnTheSpot
theorem a : 1 = 1 := by rfl
theorem a_too : 1 = 1 := by rfl
theorem b : 2 = 2 := rfl
set_option Elab.async false
theorem c : a = a := by rfl
#check c
theorem d : b = b := rfl
set_option Elab.async true
theorem e : d = d := rfl
#check d
