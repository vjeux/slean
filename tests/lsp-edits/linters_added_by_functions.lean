-- lsp-edits: module AddsLinters
-- (spec 043 FR19: what puts something into one of Lean's own registries by a function of Lean's, or takes all out of it, as a_linter_added_alone.lean by itself.)
import Lean
open Lean Elab Command
def says : Linter where
  name := `says
  run := fun stx => do
    if stx.getKind == ``Parser.Command.declaration then logInfoAt stx m!"seen: {stx[1][1][0].getId}"
-- (It doesn't say which number: linters run beside one another, so either theorem can be the first.)
def counts : IO.Ref Nat → Linter := fun r => { name := `counts, run := fun stx => do
    if stx.getKind == ``Parser.Command.declaration then
      r.modify (· + 1)
      logInfoAt stx m!"counted" }
initialize number : IO.Ref Nat ← IO.mkRef 0
elab "adds" : command => addLinter says
elab "adds_one_that_counts" : command => addLinter (counts number)
elab "removes_all" : command => lintersRef.set #[]
elab "ignores" : command => Lean.Linter.addBuiltinUnusedVariablesIgnoreFn fun _ _ _ => true
elab "nothing" : command => return
-- lsp-edits: first version
import AddsLinters
-- lsp-edits: after the same edits
nothing
theorem b : 1 = 1 := rfl
theorem c (x : Nat) : 1 = 1 := rfl
-- lsp-edits: next version
import AddsLinters
-- lsp-edits: after the same edits
ignores
theorem b : 1 = 1 := rfl
theorem c (x : Nat) : 1 = 1 := rfl
-- lsp-edits: next version
import AddsLinters
-- lsp-edits: after the same edits
adds_one_that_counts
theorem b : 1 = 1 := rfl
theorem c (x : Nat) : 1 = 1 := rfl
-- lsp-edits: next version
import AddsLinters
-- lsp-edits: after the same edits
adds
theorem b : 1 = 1 := rfl
theorem c (x : Nat) : 1 = 1 := rfl
-- lsp-edits: next version
import AddsLinters
-- lsp-edits: after the same edits
removes_all
theorem b : 1 = 1 := rfl
theorem c (x : Nat) : 1 = 1 := rfl
