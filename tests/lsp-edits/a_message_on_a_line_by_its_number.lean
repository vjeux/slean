-- lsp-edits: module OnALine
-- spec 043 FR24: a program logs a message on a line that it has as a number, and that's one of its own command's. Below an edit that adds lines it stays there, where official Lean leaves it, too.
import Lean
open Lean Elab Command
elab "says_on_line " l:num : command => do
  let msg : Message := { fileName := ← getFileName, pos := ⟨l.getNat, 0⟩, endPos := some ⟨l.getNat, 4⟩, data := m!"line {l}" }
  modify fun s => { s with messages := s.messages.add msg }
/-- The same by a function that has the line from elsewhere, and one that changes a place that it was given. -/
def onLine (line : Nat) (map : FileMap) (at_ : String.Pos.Raw) : Position :=
  if line == 0 then map.toPosition at_ else { map.toPosition at_ with line }
elab "says_there " l:num : command => do
  let pos := onLine l.getNat (← getFileMap) ((← getRef).getPos?.getD 0)
  modify fun s => { s with messages := s.messages.add { fileName := s!"{pos.line == 0}", pos, data := m!"there {l.getNat}" } }
-- lsp-edits: first version
import OnALine
theorem edited : 1 = 1 := by
  rfl
says_on_line 4
theorem between : 2 = 2 := rfl
says_there 6
theorem between2 : 3 = 3 := rfl
says_there 0
theorem last : 4 = 4 := rfl
-- more of the file, which has another number of lines than that
-- more of the file, which has another number of lines than that
-- more of the file, which has another number of lines than that
-- more of the file, which has another number of lines than that
-- more of the file, which has another number of lines than that
-- more of the file, which has another number of lines than that
-- more of the file, which has another number of lines than that
-- more of the file, which has another number of lines than that
-- more of the file, which has another number of lines than that
-- more of the file, which has another number of lines than that
-- more of the file, which has another number of lines than that
-- more of the file, which has another number of lines than that
-- lsp-edits: next version
import OnALine
theorem edited : 1 = 1 := by
  skip
  skip
  rfl
says_on_line 4
theorem between : 2 = 2 := rfl
says_there 6
theorem between2 : 3 = 3 := rfl
says_there 0
theorem last : 4 = 4 := rfl
-- more of the file, which has another number of lines than that
-- more of the file, which has another number of lines than that
-- more of the file, which has another number of lines than that
-- more of the file, which has another number of lines than that
-- more of the file, which has another number of lines than that
-- more of the file, which has another number of lines than that
-- more of the file, which has another number of lines than that
-- more of the file, which has another number of lines than that
-- more of the file, which has another number of lines than that
-- more of the file, which has another number of lines than that
-- more of the file, which has another number of lines than that
-- more of the file, which has another number of lines than that
-- lsp-edits: next version
import OnALine
theorem edited : 1 = 1 := by
  rfl
says_on_line 4
theorem between : 2 = 2 := rfl
says_there 6
theorem between2 : 3 = 3 := rfl
says_there 0
theorem last : 4 = 4 := rfl
-- more of the file, which has another number of lines than that
-- more of the file, which has another number of lines than that
-- more of the file, which has another number of lines than that
-- more of the file, which has another number of lines than that
-- more of the file, which has another number of lines than that
-- more of the file, which has another number of lines than that
-- more of the file, which has another number of lines than that
-- more of the file, which has another number of lines than that
-- more of the file, which has another number of lines than that
-- more of the file, which has another number of lines than that
-- more of the file, which has another number of lines than that
-- more of the file, which has another number of lines than that
-- lsp-edits: next version
import OnALine
theorem edited : 1 = 1 := by
  skip
  rfl
says_on_line 4
theorem between : 2 = 2 := rfl
says_there 6
theorem between2 : 3 = 3 := rfl
says_there 0
theorem last : 4 = 4 := rfl
-- more of the file, which has another number of lines than that
-- more of the file, which has another number of lines than that
-- more of the file, which has another number of lines than that
-- more of the file, which has another number of lines than that
-- more of the file, which has another number of lines than that
-- more of the file, which has another number of lines than that
-- more of the file, which has another number of lines than that
-- more of the file, which has another number of lines than that
-- more of the file, which has another number of lines than that
-- more of the file, which has another number of lines than that
-- more of the file, which has another number of lines than that
-- more of the file, which has another number of lines than that
-- lsp-edits: next version
import OnALine
theorem edited : 1 = 1 := by
  skip
  exact rfl
says_on_line 4
theorem between : 2 = 2 := rfl
says_there 6
theorem between2 : 3 = 3 := rfl
says_there 0
theorem last : 4 = 4 := rfl
-- more of the file, which has another number of lines than that
-- more of the file, which has another number of lines than that
-- more of the file, which has another number of lines than that
-- more of the file, which has another number of lines than that
-- more of the file, which has another number of lines than that
-- more of the file, which has another number of lines than that
-- more of the file, which has another number of lines than that
-- more of the file, which has another number of lines than that
-- more of the file, which has another number of lines than that
-- more of the file, which has another number of lines than that
-- more of the file, which has another number of lines than that
-- more of the file, which has another number of lines than that
