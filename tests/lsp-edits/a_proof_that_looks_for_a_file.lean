-- lsp-edits: module LooksForAFile
-- spec 043 FR39: a proof looks again and again, and without a pause, for a file that the linter of an `end` below it writes.
import Lean
open Lean Elab Command
def flag : IO System.FilePath := return (← IO.currentDir) / "flag-of-a-linter"
elab "looks_for_it" : tactic => do
  while !(← (← flag).pathExists) do pure ()
  logInfo "it's there"
  IO.FS.removeFile (← flag)
initialize addLinter {
  run := fun stx => do
    if (stx.find? (·.isOfKind ``Parser.Command.end)).isSome then IO.FS.writeFile (← flag) ""
  name := `sets_it }
-- lsp-edits: first version
import LooksForAFile
theorem above : 1 = 1 := rfl
section
theorem waits : 1 = 1 := rfl
theorem below : 2 = 2 := rfl
theorem last : 3 = 3 := rfl
-- lsp-edits: next version
import LooksForAFile
theorem above : 1 = 1 := rfl
section
theorem waits : 1 = 1 := by looks_for_it; rfl
end
theorem below : 2 = 2 := rfl
theorem last : 3 = 3 := rfl
-- lsp-edits: next version
import LooksForAFile
theorem above : 1 = 1 := rfl
section
theorem waits : 1 = 1 := by rfl
end
theorem below : 2 = 2 := rfl
theorem last : 3 = 3 := rfl
