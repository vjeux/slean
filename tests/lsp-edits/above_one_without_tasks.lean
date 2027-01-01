-- lsp-edits: module WaitsForThoseAbove
-- spec 043 FR39: `Elab.async` is off from the middle of the file on. The linter of a command there runs on the spot, and finds in the cell what that of `slow` has left, which runs as a task and takes its time:
-- it's through by then, as `pause` takes longer. A build that's given its commands doesn't elaborate `pause` again. So whoever runs on the spot has to wait for the linters above it.
import Lean
open Lean Elab Command
initialize seen : IO.Ref (Array Name) ← IO.mkRef #[]
initialize addLinter {
  run := fun stx => do
    if stx.isOfKind ``Parser.Command.declaration then
      let name := stx[1][1][0].getId
      if name.toString.startsWith "says" then logInfoAt stx m!"before {name}: {← seen.get}"
      if name.toString.startsWith "slow" then
        IO.sleep 300
        seen.modify (·.push name)
  name := `says_who_came_before }
elab "pause" : command => IO.sleep 900
-- (whether `pause` is given back goes by what those above it left: so that's known once this has run)
elab "check" : command => do
  if ((← getEnv).checked.get.find? `nobody).isSome then logInfo "there"
-- lsp-edits: first version
import WaitsForThoseAbove
-- lsp-edits: after the same edits
theorem slow : 1 = 1 := rfl
theorem between : 1 = 1 := rfl
check
pause
set_option Elab.async false
theorem says : 1 = 1 := rfl
theorem says_too : 1 = 1 := rfl
-- lsp-edits: next version
import WaitsForThoseAbove
-- lsp-edits: after the same edits
theorem slow : 2 = 2 := rfl
theorem between : 1 = 1 := rfl
check
pause
set_option Elab.async false
theorem says : 1 = 1 := rfl
theorem says_too : 1 = 1 := rfl
-- lsp-edits: next version
import WaitsForThoseAbove
-- lsp-edits: after the same edits
theorem slow_too : 2 = 2 := rfl
theorem between : 1 = 1 := rfl
check
pause
set_option Elab.async false
theorem says : 1 = 1 := rfl
theorem says_too : 1 = 1 := rfl
