-- spec 043 FR6: a command that reads the file map (its number of lines) records no read, so
-- an edit that adds a line above it declines when its message shows a number near the count.
import Lean
open Lean Elab Command

elab "#lines" : command => do
  logInfo m!"{(← getFileMap).positions.size} lines"

theorem a (n : Nat) : n + 0 = n := by
  simp

#lines
-- incr-edits: next version (declined)
-- spec 043 FR6: a command that reads the file map (its number of lines) records no read, so
-- an edit that adds a line above it declines when its message shows a number near the count.
import Lean
open Lean Elab Command

elab "#lines" : command => do
  logInfo m!"{(← getFileMap).positions.size} lines"

theorem a (n : Nat) : n + 0 = n := by
  skip
  simp

#lines
