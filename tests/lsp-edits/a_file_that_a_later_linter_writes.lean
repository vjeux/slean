-- lsp-edits: module LooksForAFile
-- spec 043 FR39: after the edit a proof looks again and again, without sleeping, whether a file is there, which the linter of a command below it writes.
import Lean
open Lean Elab Command
elab "looks_for_a_file" : tactic => do
  while !(← System.FilePath.pathExists "written_by_a_linter.txt") do pure ()
  IO.FS.removeFile "written_by_a_linter.txt"
  logInfo "it's there"
initialize addLinter {
  run := fun stx => do
    if (stx.find? (·.isOfKind ``Parser.Command.end)).isSome then
      if stx.getNumArgs > 0 then IO.FS.writeFile "written_by_a_linter.txt" ""
  name := `writes_it }
-- lsp-edits: first version
import LooksForAFile
-- lsp-edits: after the same edits
theorem above : 1 = 1 := rfl
theorem waits : 1 = 1 := rfl
theorem below : 2 = 2 := rfl
-- lsp-edits: next version
import LooksForAFile
-- lsp-edits: after the same edits
theorem above : 1 = 1 := rfl
section
theorem waits : 1 = 1 := by looks_for_a_file; rfl
end
theorem below : 2 = 2 := rfl
