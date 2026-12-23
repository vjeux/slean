-- spec 043 FR24: a command below an edit can log a message that isn't in its own lines. Above the edit it stays where it
-- is; anywhere else only the command itself knows where it stands now, so it's elaborated again: at another command
-- below the edit, which moved, on a line that the edit took or gave, or on one that the program says.
import Lean
open Lean Elab Command

def early := 1

/-- Logs a message where `n` is declared. -/
elab "#point " n:ident : command => do
  let some r ← findDeclarationRanges? n.getId | throwError "no ranges"
  let msg : Message := {
    fileName := ← getFileName, pos := r.range.pos, endPos := some r.range.endPos, data := m!"here is {n}" }
  modify fun s => { s with messages := s.messages.add msg }

/-- Logs a message on the line `l`, whatever stands there. -/
elab "#line " l:num : command => do
  let msg : Message := { fileName := ← getFileName, pos := ⟨l.getNat, 0⟩, data := m!"line {l}" }
  modify fun s => { s with messages := s.messages.add msg }

theorem edited : 1 = 1 := by
  rfl

theorem below : 2 = 2 := rfl
#point early
#line 3
#check below
#point below
#line 22
#line 30
#line 18446744073709551615
#point early
-- incr-edits: next version (spliced)
-- spec 043 FR24: a command below an edit can log a message that isn't in its own lines. Above the edit it stays where it
-- is; anywhere else only the command itself knows where it stands now, so it's elaborated again: at another command
-- below the edit, which moved, on a line that the edit took or gave, or on one that the program says.
import Lean
open Lean Elab Command

def early := 1

/-- Logs a message where `n` is declared. -/
elab "#point " n:ident : command => do
  let some r ← findDeclarationRanges? n.getId | throwError "no ranges"
  let msg : Message := {
    fileName := ← getFileName, pos := r.range.pos, endPos := some r.range.endPos, data := m!"here is {n}" }
  modify fun s => { s with messages := s.messages.add msg }

/-- Logs a message on the line `l`, whatever stands there. -/
elab "#line " l:num : command => do
  let msg : Message := { fileName := ← getFileName, pos := ⟨l.getNat, 0⟩, data := m!"line {l}" }
  modify fun s => { s with messages := s.messages.add msg }

theorem edited : 1 = 1 := by
  skip
  skip
  rfl

theorem below : 2 = 2 := rfl
#point early
#line 3
#check below
#point below
#line 22
#line 30
#line 18446744073709551615
#point early
-- incr-edits: next version (spliced)
-- spec 043 FR24: a command below an edit can log a message that isn't in its own lines. Above the edit it stays where it
-- is; anywhere else only the command itself knows where it stands now, so it's elaborated again: at another command
-- below the edit, which moved, on a line that the edit took or gave, or on one that the program says.
import Lean
open Lean Elab Command

def early := 1

/-- Logs a message where `n` is declared. -/
elab "#point " n:ident : command => do
  let some r ← findDeclarationRanges? n.getId | throwError "no ranges"
  let msg : Message := {
    fileName := ← getFileName, pos := r.range.pos, endPos := some r.range.endPos, data := m!"here is {n}" }
  modify fun s => { s with messages := s.messages.add msg }

/-- Logs a message on the line `l`, whatever stands there. -/
elab "#line " l:num : command => do
  let msg : Message := { fileName := ← getFileName, pos := ⟨l.getNat, 0⟩, data := m!"line {l}" }
  modify fun s => { s with messages := s.messages.add msg }

theorem edited : 1 = 1 := by
  rfl

theorem below : 2 = 2 := rfl
#point early
#line 3
#check below
#point below
#line 22
#line 30
#line 18446744073709551615
#point early
