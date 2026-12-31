-- lsp-edits: module RegistersAlone
-- A command that did nothing adds a linter to Lean's own list of them now. The commands below ask for nothing that's otherwise, but the linter has something to say of each. (spec 043 FR19: slean's own code reads that
-- list, and tells nobody.)
import Lean
open Lean Elab Command
def says : Linter where
  name := `says
  run := fun stx => do
    if stx.getKind == ``Parser.Command.declaration then logInfoAt stx m!"seen: {stx[1][1][0].getId}"
elab "adds_a_linter" : command => lintersRef.modify (·.push says)
elab "nothing" : command => return
-- lsp-edits: first version
import RegistersAlone
-- lsp-edits: after the same edits
nothing
theorem b : 1 = 1 := rfl
theorem c : 1 = 1 := rfl
-- lsp-edits: next version
import RegistersAlone
-- lsp-edits: after the same edits
adds_a_linter
theorem b : 1 = 1 := rfl
theorem c : 1 = 1 := rfl
-- lsp-edits: next version
import RegistersAlone
-- lsp-edits: after the same edits
adds_a_linter
-- a line more
theorem b : 1 = 1 := rfl
theorem c : 1 = 1 := rfl
