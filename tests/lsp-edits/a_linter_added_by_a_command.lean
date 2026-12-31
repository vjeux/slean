-- lsp-edits: module Registers
-- A command adds a linter to Lean's own list of them, while the file is elaborated: from there on it runs, and slean's own code looks into that list and tells nobody. The commands below ask for nothing else.
import Lean
open Lean Elab Command
def says : Linter where
  name := `says
  run := fun stx => do
    if stx.getKind == ``Parser.Command.declaration then logInfoAt stx m!"seen: {stx[1][1][0].getId}"
elab "adds_a_linter" : command => lintersRef.modify (·.push says)
elab "says_slowly " s:str : command => do IO.sleep 700; logInfo m!"{s.getString}"
-- lsp-edits: first version
import Registers
-- lsp-edits: after the same edits
theorem edited : 1 = 1 := rfl
says_slowly "one"
theorem b : 1 = 1 := rfl
theorem c : 1 = 1 := rfl
-- lsp-edits: next version
import Registers
-- lsp-edits: after the same edits
theorem edited : 1 = 1 := by rfl
says_slowly "one"
adds_a_linter
theorem b : 1 = 1 := rfl
theorem c : 1 = 1 := rfl
-- lsp-edits: next version
import Registers
-- lsp-edits: after the same edits
theorem edited : 1 = 1 := by decide
says_slowly "one"
theorem b : 1 = 1 := rfl
theorem c : 1 = 1 := rfl
