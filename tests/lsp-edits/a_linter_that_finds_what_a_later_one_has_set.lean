-- lsp-edits: module LinterReadsLater
-- spec 043 FR39: a linter takes its time, and then finds in a cell what a linter of a command below it has set, which waits for nobody in Lean.
import Lean
open Lean Elab Command
initialize kept : IO.Ref Nat ← IO.mkRef 0
initialize addLinter {
  run := fun stx => do
    if stx.isOfKind ``Parser.Command.declaration then
      let name := stx[1][1][0].getId
      if name == `looks then
        IO.sleep 700
        logInfoAt stx m!"it's {← kept.get}"
      if name == `sets then kept.set 7
  name := `looks_later }
-- lsp-edits: first version
import LinterReadsLater
theorem above : 1 = 1 := rfl
theorem looks : 1 = 1 := rfl
theorem between : 1 = 1 := rfl
theorem sets : 2 = 2 := rfl
theorem last : 3 = 3 := rfl
-- lsp-edits: next version
import LinterReadsLater
theorem above : 1 = 1 := by rfl
theorem looks : 1 = 1 := rfl
theorem between : 1 = 1 := rfl
theorem sets : 2 = 2 := rfl
theorem last : 3 = 3 := rfl
-- lsp-edits: next version
import LinterReadsLater
theorem above : 1 = 1 := by rfl
theorem looks : 1 = 1 := by rfl
theorem between : 1 = 1 := rfl
theorem sets : 2 = 2 := rfl
theorem last : 3 = 3 := rfl
