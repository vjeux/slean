-- lsp-edits: module ProofSets
-- spec 043 FR39: a linter had read a cell which nobody wrote. After the edit a proof above its command, which asks another cell twice, works for a while and then sets that one.
import Lean
open Lean Elab Command
initialize kept : IO.Ref Nat ← IO.mkRef 0
initialize other : IO.Ref Nat ← IO.mkRef 0
def busy (k : Nat) : BaseIO Nat := do
  let mut n := 0
  for i in [0:k] do n := (n * 31 + i) % 1000003
  pure n
elab "works" : command => do
  if (← busy 90000000) == 1000004 then throwError "never"
elab "sets_it" : tactic => do
  if (← other.get) + (← other.get) == 1 then throwError "never"
  if (← busy 30000000) == 1000004 then throwError "never"
  kept.set 7
initialize addLinter {
  run := fun stx => do
    if stx.isOfKind ``Parser.Command.declaration then
      if stx[1][1][0].getId == `last then
        if (← kept.get) != 0 then logInfoAt stx m!"it's {← kept.get}"
  name := `looks_once }
-- lsp-edits: first version
import ProofSets
-- lsp-edits: after the same edits
theorem above : 1 = 1 := by rfl
works
theorem last : 3 = 3 := rfl
-- lsp-edits: next version
import ProofSets
-- lsp-edits: after the same edits
theorem above : 1 = 1 := by sets_it; rfl
works
theorem last : 3 = 3 := rfl
