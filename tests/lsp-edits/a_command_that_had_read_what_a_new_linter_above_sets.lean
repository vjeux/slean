-- lsp-edits: module DefinesWhatLies
-- spec 043 FR39: a command that says nothing had read a cell which nobody wrote. After the edit the linter of an `end` above it sets that, long before the command would run.
import Lean
open Lean Elab Command
initialize kept : IO.Ref Nat ← IO.mkRef 0
elab "works" : command => do
  let mut n := 0
  for i in [0:60000000] do n := (n * 31 + i) % 1000003
  if n == 1000004 then throwError "never"
elab "defines " n:ident : command => do
  let k ← kept.get
  elabCommand (← `(def $n : Nat := $(quote k)))
initialize addLinter {
  run := fun stx => do
    if (stx.find? (·.isOfKind ``Parser.Command.end)).isSome then kept.set 7
  name := `sets_it }
-- lsp-edits: first version
import DefinesWhatLies
-- lsp-edits: after the same edits
theorem above : 1 = 1 := rfl
works
defines x
#print x
-- lsp-edits: next version
import DefinesWhatLies
-- lsp-edits: after the same edits
section
theorem above : 1 = 1 := rfl
end
works
defines x
#print x
