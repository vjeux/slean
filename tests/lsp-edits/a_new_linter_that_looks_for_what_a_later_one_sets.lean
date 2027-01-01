-- lsp-edits: module NewLinterLooks
-- spec 043 FR39: a linter of an edited command looks again and again, and without a pause, for what a linter of a command below it sets. No linter had used that cell before but the one that sets it.
import Lean
open Lean Elab Command
initialize kept : IO.Ref Nat ← IO.mkRef 0
initialize addLinter {
  run := fun stx => do
    if stx.isOfKind ``Parser.Command.declaration then
      let name := stx[1][1][0].getId
      if name == `looks then
        while (← kept.get) == 0 do pure ()
        logInfoAt stx m!"it's {← kept.get}"
      if name == `sets then kept.set 7
  name := `looks_for_it }
-- lsp-edits: first version
import NewLinterLooks
theorem above : 1 = 1 := rfl
theorem plain : 1 = 1 := rfl
theorem between : 1 = 1 := rfl
theorem sets : 2 = 2 := rfl
theorem last : 3 = 3 := rfl
-- lsp-edits: next version
import NewLinterLooks
theorem above : 1 = 1 := rfl
theorem looks : 1 = 1 := rfl
theorem between : 1 = 1 := rfl
theorem sets : 2 = 2 := rfl
theorem last : 3 = 3 := rfl
-- lsp-edits: next version
import NewLinterLooks
theorem above : 1 = 1 := rfl
theorem other : 1 = 1 := rfl
theorem between : 1 = 1 := rfl
theorem sets : 2 = 2 := rfl
theorem last : 3 = 3 := rfl
