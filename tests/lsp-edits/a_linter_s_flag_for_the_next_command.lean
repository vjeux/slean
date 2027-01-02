-- lsp-edits: module HandsAFlagOn
-- spec 043 FR21, FR39: a stateful linter hands one flag from command to command, as Mathlib's header linter does: whether none but options has come yet. It says something of the first other one.
import Lean
open Lean Elab Command
initialize
  let _ ← registerStatefulLinter (σ := Bool) (τ := Unit) true (post := fun stx atStart _ _ _ => do
    if !atStart then return false
    if stx.isOfKind ``Parser.Command.set_option then return true
    unless stx.isOfKind ``Parser.Command.moduleDoc do logInfoAt stx "this should be a module's documentation"
    return false)
-- lsp-edits: first version
import HandsAFlagOn
set_option autoImplicit false
/-! Of this file. -/
theorem a : 1 = 1 := rfl
theorem b : 2 = 2 := rfl
theorem c : a = a := rfl
theorem d : b = b := rfl
-- lsp-edits: next version (spliced)
import HandsAFlagOn
set_option autoImplicit false
/-! Of this file. -/
theorem a : 1 = 1 := by rfl
theorem b : 2 = 2 := rfl
theorem c : a = a := rfl
theorem d : b = b := rfl
-- lsp-edits: next version (spliced)
import HandsAFlagOn
set_option autoImplicit false
/-! Of this file,
on two lines. -/
theorem a : 1 = 1 := by rfl
theorem b : 2 = 2 := rfl
theorem c : a = a := rfl
theorem d : b = b := rfl
-- lsp-edits: next version
import HandsAFlagOn
set_option autoImplicit false
theorem a : 1 = 1 := by rfl
theorem b : 2 = 2 := rfl
theorem c : a = a := rfl
theorem d : b = b := rfl
-- lsp-edits: next version
import HandsAFlagOn
theorem first : 3 = 3 := rfl
set_option autoImplicit false
theorem a : 1 = 1 := by rfl
theorem b : 2 = 2 := rfl
theorem c : a = a := rfl
theorem d : b = b := rfl
-- lsp-edits: next version
import HandsAFlagOn
set_option autoImplicit false
set_option relaxedAutoImplicit false
/-! Of this file. -/
theorem a : 1 = 1 := by rfl
theorem b : 2 = 2 := rfl
theorem c : a = a := rfl
theorem d : b = b := rfl
-- lsp-edits: next version
import HandsAFlagOn
