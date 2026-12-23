-- spec 043 FR23: a later command that reads the file's text is elaborated again; the outputs are byte for byte a
-- run without the snapshot's. The edit adds no line, so no count of lines gives it away.
import Lean
open Lean Elab Command

theorem edited (n : Nat) : n + 0 = n := by simp

run_cmd logInfo m!"{(← getFileMap).source.length}"

theorem late (n : Nat) : n = n := rfl
-- incr-edits: next version (declined)
-- spec 043 FR23: a later command that reads the file's text is elaborated again; the outputs are byte for byte a
-- run without the snapshot's. The edit adds no line, so no count of lines gives it away.
import Lean
open Lean Elab Command

theorem edited (n : Nat) : n + 0 = n := by simp only [Nat.add_zero]

run_cmd logInfo m!"{(← getFileMap).source.length}"

theorem late (n : Nat) : n = n := rfl
-- incr-edits: next version (declined)
-- spec 043 FR23: a later command that reads the file's text is elaborated again; the outputs are byte for byte a
-- run without the snapshot's. The edit adds no line, so no count of lines gives it away.
import Lean
open Lean Elab Command

theorem edited (n : Nat) : n + 0 = n := by simp only [Nat.add_zero]

theorem late (n : Nat) : n = n := by rfl
