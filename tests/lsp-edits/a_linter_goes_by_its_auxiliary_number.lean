-- lsp-edits: module ByAuxiliaryNumbers
-- spec 043 FR38: a linter says something only where the number that its task has for auxiliary declarations can be divided by three, and looks where the command stands. The edits count that generator on by another number, and the one of fresh names not. In the editor a command whose
-- linter reads such a number is elaborated again there, as one is whose linter reads a fresh name's: linters that run again without it have the numbers that they had.
import Lean
open Lean Elab Command
elab "counts_auxiliary_ones_on_by " n:num : command => modify fun s => { s with auxDeclNGen := { s.auxDeclNGen with idx := s.auxDeclNGen.idx + n.getNat } }
def says (stx : Syntax) (what : String) (n : Nat) : CommandElabM Unit := do
  let some at_ := stx.getPos? | return
  let line := ((← getFileMap).toPosition at_).line
  if stx.isOfKind ``Parser.Command.declaration && line > 2 && n % 3 == 0 then logInfoAt stx what
initialize addLinter {
  run := fun stx => do if let n :: _ := (← get).auxDeclNGen.parentIdxs then says stx "its auxiliary number" n
  name := `by_its_auxiliary_number }
-- lsp-edits: first version
import ByAuxiliaryNumbers
counts_auxiliary_ones_on_by 3
theorem a0 : 0 + 1 = 1 := rfl
theorem a1 : 1 + 1 = 2 := rfl
theorem a2 : 2 + 1 = 3 := rfl
theorem a3 : 3 + 1 = 4 := rfl
theorem a4 : 4 + 1 = 5 := rfl
theorem a5 : 5 + 1 = 6 := rfl
theorem a6 : 6 + 1 = 7 := rfl
-- lsp-edits: next version
import ByAuxiliaryNumbers
counts_auxiliary_ones_on_by 4
theorem a0 : 0 + 1 = 1 := rfl
theorem a1 : 1 + 1 = 2 := rfl
theorem a2 : 2 + 1 = 3 := rfl
theorem a3 : 3 + 1 = 4 := rfl
theorem a4 : 4 + 1 = 5 := rfl
theorem a5 : 5 + 1 = 6 := rfl
theorem a6 : 6 + 1 = 7 := rfl
-- lsp-edits: next version
import ByAuxiliaryNumbers
counts_auxiliary_ones_on_by 5
theorem a0 : 0 + 1 = 1 := rfl
theorem a1 : 1 + 1 = 2 := rfl
theorem a2 : 2 + 1 = 3 := rfl
theorem a3 : 3 + 1 = 4 := rfl
theorem a4 : 4 + 1 = 5 := rfl
theorem a5 : 5 + 1 = 6 := rfl
theorem a6 : 6 + 1 = 7 := rfl
-- lsp-edits: next version
import ByAuxiliaryNumbers
counts_auxiliary_ones_on_by 5
-- a line more
-- a line more
theorem a0 : 0 + 1 = 1 := rfl
theorem a1 : 1 + 1 = 2 := rfl
theorem a2 : 2 + 1 = 3 := rfl
theorem a3 : 3 + 1 = 4 := rfl
theorem a4 : 4 + 1 = 5 := rfl
theorem a5 : 5 + 1 = 6 := rfl
theorem a6 : 6 + 1 = 7 := rfl
