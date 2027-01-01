-- lsp-edits: module CommandReadsLater
-- spec 043 FR39: a command takes its time, and defines something by what it finds in a cell then. No linter had used that cell, until an edited command further up has one write it.
import Lean
open Lean Elab Command
initialize kept : IO.Ref Nat ← IO.mkRef 0
initialize addLinter {
  run := fun stx => do
    if stx.isOfKind ``Parser.Command.declaration && stx[1][1][0].getId == `sets then kept.set 7
  name := `sets_it }
elab "defines_it" : command => do
  IO.sleep 500
  let n ← kept.get
  elabCommand (← `(def $(mkIdent `found) : Nat := $(quote n)))
-- lsp-edits: first version
import CommandReadsLater
theorem other : 1 = 1 := rfl
theorem between : 1 = 1 := rfl
defines_it
#print found
-- lsp-edits: next version
import CommandReadsLater
theorem sets : 1 = 1 := rfl
theorem between : 1 = 1 := rfl
defines_it
#print found
-- lsp-edits: next version
import CommandReadsLater
-- lsp-edits: after the same edits
theorem other_one : 1 = 1 := rfl
theorem between : 1 = 1 := rfl
defines_it
#print found
