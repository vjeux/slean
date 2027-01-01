-- lsp-edits: module CountsWithoutTasks
-- spec 043 FR39: with `Elab.async` off a command's linters run before the next command does. So one of a command that's elaborated finds in the cell what those above it have left, also where these were given back
-- and have their turn beside.
import Lean
open Lean Elab Command
initialize seen : IO.Ref (Array Name) ← IO.mkRef #[]
initialize addLinter {
  run := fun stx => do
    if stx.isOfKind ``Parser.Command.declaration then
      let name := stx[1][1][0].getId
      let before ← seen.get
      if name.toString.startsWith "says" then logInfoAt stx m!"before {name}: {before}"
      seen.set (before.push name)
  name := `says_who_came_before }
-- lsp-edits: first version
import CountsWithoutTasks
-- lsp-edits: after the same edits
set_option Elab.async false
theorem a : 1 = 1 := rfl
theorem b : 1 = 1 := rfl
theorem c : 1 = 1 := rfl
theorem d : 1 = 1 := rfl
theorem says_e : 1 = 1 := rfl
theorem f : 1 = 1 := rfl
theorem g : 1 = 1 := rfl
theorem says_h : 1 = 1 := rfl
-- lsp-edits: next version
import CountsWithoutTasks
-- lsp-edits: after the same edits
set_option Elab.async false
theorem a : 1 = 1 := rfl
theorem b : 1 = 1 := rfl
theorem c : 1 = 1 := rfl
theorem d : 1 = 1 := by rfl
theorem says_e : 1 = 1 := rfl
theorem f : 1 = 1 := rfl
theorem g : 1 = 1 := rfl
theorem says_h : 1 = 1 := rfl
-- lsp-edits: next version
import CountsWithoutTasks
-- lsp-edits: after the same edits
set_option Elab.async false
theorem a : 1 = 1 := rfl
theorem b : 1 = 1 := rfl
theorem c : 1 = 1 := rfl
theorem d2 : 1 = 1 := by rfl
theorem says_e : 1 = 1 := rfl
theorem f : 1 = 1 := rfl
theorem g : 1 = 1 := rfl
theorem says_h : 1 = 1 := rfl
-- lsp-edits: next version
import CountsWithoutTasks
-- lsp-edits: after the same edits
set_option Elab.async false
theorem a : 1 = 1 := rfl
theorem b : 1 = 1 := rfl
theorem c : 1 = 1 := rfl
theorem d2 : 1 = 1 := by rfl
theorem says_e : 1 = 1 := by rfl
theorem f : 1 = 1 := rfl
theorem g : 1 = 1 := rfl
theorem says_h : 1 = 1 := rfl
-- lsp-edits: next version
import CountsWithoutTasks
-- lsp-edits: after the same edits
set_option Elab.async false
theorem a : 1 = 1 := by rfl
theorem b : 1 = 1 := rfl
theorem c : 1 = 1 := rfl
theorem d2 : 1 = 1 := by rfl
theorem says_e : 1 = 1 := by rfl
theorem f : 1 = 1 := rfl
theorem g : 1 = 1 := rfl
theorem says_h : 1 = 1 := rfl
