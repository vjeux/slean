-- lsp-edits: module AskedInVain
-- spec 043 FR39: a linter had asked a cell of its own twice and found the same, as one does that keeps something there. After the edit it looks there again and again, without a pause, for what the linter of a command below it sets.
import Lean
open Lean Elab Command
initialize kept : IO.Ref Nat ← IO.mkRef 0
initialize addLinter {
  run := fun stx => do
    if stx.isOfKind ``Parser.Command.declaration then
      let name := stx[1][1][0].getId
      if name == `above || name == `looks then
        if (← kept.get) + (← kept.get) + (← kept.get) == 1 then logInfoAt stx "never"
      if name == `looks then
        while (← kept.get) == 0 do pure ()
        logInfoAt stx m!"it's {← kept.get}"
      if name == `sets then kept.set 7
  name := `looks_for_it }
-- lsp-edits: first version
import AskedInVain
-- lsp-edits: after the same edits
theorem above : 1 = 1 := rfl
theorem plain : 1 = 1 := rfl
theorem between : 1 = 1 := rfl
theorem sets : 2 = 2 := rfl
theorem last : 3 = 3 := rfl
-- lsp-edits: next version
import AskedInVain
-- lsp-edits: after the same edits
theorem above : 1 = 1 := rfl
theorem looks : 1 = 1 := rfl
theorem between : 1 = 1 := rfl
theorem sets : 2 = 2 := rfl
theorem last : 3 = 3 := rfl
-- lsp-edits: next version
import AskedInVain
-- lsp-edits: after the same edits
theorem above : 1 = 1 := by rfl
theorem looks : 1 = 1 := rfl
theorem between : 1 = 1 := rfl
theorem sets : 2 = 2 := rfl
theorem last : 3 = 3 := rfl
