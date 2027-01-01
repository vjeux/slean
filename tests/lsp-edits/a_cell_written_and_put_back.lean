-- lsp-edits: module PutsBack
-- spec 043 FR39: a linter writes a cell and puts back what was there, but for one command, where it adds one to it. The next linter of each command looks whether there's an even number, and the first one that finds it says so, at
-- the beginning of the file. (What the first one writes in between is odd or even as the number was, whoever comes meanwhile.)
import Lean
open Lean Elab Command
initialize holds : IO.Ref Nat ← IO.mkRef 3
initialize said : IO.Ref Bool ← IO.mkRef false
initialize addLinter {
  run := fun stx => do
    let adds := (stx.find? fun s => s.isIdent && s.getId == `keeps).isSome
    holds.modify (· + 2)
    holds.modify fun n => if adds then n - 1 else n - 2
  name := `puts_back }
initialize addLinter {
  run := fun _ => do
    if (← holds.get) % 2 == 0 then
      unless ← said.modifyGet fun was => (was, true) do logInfoAt (Syntax.atom (.synthetic ⟨0⟩ ⟨1⟩) "") m!"it's even"
  name := `says_it }
-- lsp-edits: first version
import PutsBack
-- lsp-edits: after the same edits
theorem a : 1 = 1 := rfl
theorem b : 1 = 1 := rfl
theorem c : 1 = 1 := rfl
theorem d : 1 = 1 := rfl
-- lsp-edits: next version
import PutsBack
-- lsp-edits: after the same edits
theorem a : 1 = 1 := rfl
theorem keeps : 1 = 1 := rfl
theorem c : 1 = 1 := rfl
theorem d : 1 = 1 := rfl
-- lsp-edits: next version
import PutsBack
-- lsp-edits: after the same edits
theorem a : 1 = 1 := rfl
theorem keeps : 1 = 1 := rfl
theorem keeps.too : 1 = 1 := rfl
theorem c : 1 = 1 := rfl
theorem d : 1 = 1 := rfl
-- lsp-edits: next version
import PutsBack
-- lsp-edits: after the same edits
theorem a : 1 = 1 := rfl
theorem b : 1 = 1 := rfl
theorem c : 1 = 1 := rfl
theorem d : 1 = 1 := rfl
