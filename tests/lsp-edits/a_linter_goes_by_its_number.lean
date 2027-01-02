-- lsp-edits: module GoesByItsNumber
-- spec 043 FR38, FR39: a linter says something only where the number of the task that it runs in and its command's line make a sum that can be divided by three, and another one where that's so of the number which the task has for auxiliary declarations. The edits count both generators
-- on by another number, or put lines above, and a build that gives the commands below back has these linters run alone: with the numbers that they have in a run from nothing. The last two versions have numbers past a machine word.
import Lean
open Lean Elab Command
elab "counts_on_by " n:num : command => modify fun s => { s with ngen := { s.ngen with idx := s.ngen.idx + n.getNat }, auxDeclNGen := { s.auxDeclNGen with idx := s.auxDeclNGen.idx + n.getNat } }
def says (stx : Syntax) (what : String) (n : Nat) : CommandElabM Unit := do
  let some at_ := stx.getPos? | return
  let line := ((← getFileMap).toPosition at_).line
  if stx.isOfKind ``Parser.Command.declaration && (n + line) % 3 == 0 then logInfoAt stx what
initialize addLinter {
  run := fun stx => do if let .num _ n := (← get).ngen.namePrefix then says stx "its task's number" n
  name := `by_the_number_of_its_task }
initialize addLinter {
  run := fun stx => do if let n :: _ := (← get).auxDeclNGen.parentIdxs then says stx "its auxiliary number" n
  name := `by_its_auxiliary_number }
-- lsp-edits: first version
import GoesByItsNumber
counts_on_by 3
theorem a0 : 0 + 1 = 1 := rfl
theorem a1 : 1 + 1 = 2 := rfl

theorem a2 : 2 + 1 = 3 := rfl
theorem a3 : 3 + 1 = 4 := rfl

theorem a4 : 4 + 1 = 5 := rfl
theorem a5 : 5 + 1 = 6 := rfl

theorem a6 : 6 + 1 = 7 := rfl
theorem a7 : 7 + 1 = 8 := rfl

theorem a8 : 8 + 1 = 9 := rfl
theorem a9 : 9 + 1 = 10 := rfl

theorem a10 : 10 + 1 = 11 := rfl
theorem a11 : 11 + 1 = 12 := rfl

-- lsp-edits: next version
import GoesByItsNumber
counts_on_by 4
theorem a0 : 0 + 1 = 1 := rfl
theorem a1 : 1 + 1 = 2 := rfl

theorem a2 : 2 + 1 = 3 := rfl
theorem a3 : 3 + 1 = 4 := rfl

theorem a4 : 4 + 1 = 5 := rfl
theorem a5 : 5 + 1 = 6 := rfl

theorem a6 : 6 + 1 = 7 := rfl
theorem a7 : 7 + 1 = 8 := rfl

theorem a8 : 8 + 1 = 9 := rfl
theorem a9 : 9 + 1 = 10 := rfl

theorem a10 : 10 + 1 = 11 := rfl
theorem a11 : 11 + 1 = 12 := rfl

-- lsp-edits: next version
import GoesByItsNumber
counts_on_by 5
theorem a0 : 0 + 1 = 1 := rfl
theorem a1 : 1 + 1 = 2 := rfl

theorem a2 : 2 + 1 = 3 := rfl
theorem a3 : 3 + 1 = 4 := rfl

theorem a4 : 4 + 1 = 5 := rfl
theorem a5 : 5 + 1 = 6 := rfl

theorem a6 : 6 + 1 = 7 := rfl
theorem a7 : 7 + 1 = 8 := rfl

theorem a8 : 8 + 1 = 9 := rfl
theorem a9 : 9 + 1 = 10 := rfl

theorem a10 : 10 + 1 = 11 := rfl
theorem a11 : 11 + 1 = 12 := rfl

-- lsp-edits: next version
import GoesByItsNumber
counts_on_by 5
-- a line more
-- a line more
theorem a0 : 0 + 1 = 1 := rfl
theorem a1 : 1 + 1 = 2 := rfl

theorem a2 : 2 + 1 = 3 := rfl
theorem a3 : 3 + 1 = 4 := rfl

theorem a4 : 4 + 1 = 5 := rfl
theorem a5 : 5 + 1 = 6 := rfl

theorem a6 : 6 + 1 = 7 := rfl
theorem a7 : 7 + 1 = 8 := rfl

theorem a8 : 8 + 1 = 9 := rfl
theorem a9 : 9 + 1 = 10 := rfl

theorem a10 : 10 + 1 = 11 := rfl
theorem a11 : 11 + 1 = 12 := rfl

-- lsp-edits: next version
import GoesByItsNumber
counts_on_by 18446744073709551616
theorem a0 : 0 + 1 = 1 := rfl
theorem a1 : 1 + 1 = 2 := rfl

theorem a2 : 2 + 1 = 3 := rfl
theorem a3 : 3 + 1 = 4 := rfl

theorem a4 : 4 + 1 = 5 := rfl
theorem a5 : 5 + 1 = 6 := rfl

theorem a6 : 6 + 1 = 7 := rfl
theorem a7 : 7 + 1 = 8 := rfl

theorem a8 : 8 + 1 = 9 := rfl
theorem a9 : 9 + 1 = 10 := rfl

theorem a10 : 10 + 1 = 11 := rfl
theorem a11 : 11 + 1 = 12 := rfl

-- lsp-edits: next version
import GoesByItsNumber
counts_on_by 18446744073709551616
-- a line more
theorem a0 : 0 + 1 = 1 := rfl
theorem a1 : 1 + 1 = 2 := rfl

theorem a2 : 2 + 1 = 3 := rfl
theorem a3 : 3 + 1 = 4 := rfl

theorem a4 : 4 + 1 = 5 := rfl
theorem a5 : 5 + 1 = 6 := rfl

theorem a6 : 6 + 1 = 7 := rfl
theorem a7 : 7 + 1 = 8 := rfl

theorem a8 : 8 + 1 = 9 := rfl
theorem a9 : 9 + 1 = 10 := rfl

theorem a10 : 10 + 1 = 11 := rfl
theorem a11 : 11 + 1 = 12 := rfl

-- lsp-edits: next version
import GoesByItsNumber
counts_on_by 18446744073709551616
-- a line more
-- a line more
-- a line more
theorem a0 : 0 + 1 = 1 := rfl
theorem a1 : 1 + 1 = 2 := rfl

theorem a2 : 2 + 1 = 3 := rfl
theorem a3 : 3 + 1 = 4 := rfl

theorem a4 : 4 + 1 = 5 := rfl
theorem a5 : 5 + 1 = 6 := rfl

theorem a6 : 6 + 1 = 7 := rfl
theorem a7 : 7 + 1 = 8 := rfl

theorem a8 : 8 + 1 = 9 := rfl
theorem a9 : 9 + 1 = 10 := rfl

theorem a10 : 10 + 1 = 11 := rfl
theorem a11 : 11 + 1 = 12 := rfl

