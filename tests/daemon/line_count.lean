-- spec 030 FR18: a command that reads the file map (here its number of lines, as Mathlib's
-- longFile linter does) records no read: an edit that adds a line above it must not keep its
-- message, which would show the old count.
import Lean
open Lean Elab Command

elab "#lines" : command => do
  logInfo m!"{(← getFileMap).positions.size} lines"

theorem a (n : Nat) : n + 0 = n := by
  simp

#lines
-- daemon-check: next version
-- spec 030 FR18: a command that reads the file map (here its number of lines, as Mathlib's
-- longFile linter does) records no read: an edit that adds a line above it must not keep its
-- message, which would show the old count.
import Lean
open Lean Elab Command

elab "#lines" : command => do
  logInfo m!"{(← getFileMap).positions.size} lines"

theorem a (n : Nat) : n + 0 = n := by
  skip
  simp

#lines
