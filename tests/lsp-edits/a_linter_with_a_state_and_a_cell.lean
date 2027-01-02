-- lsp-edits: module AStateAndACell
-- spec 043 FR21, FR39: a stateful linter keeps something in a reference cell beside what it hands on. Each waits for the one above it, so the cell has what those above have left there, and a build that gives commands back has to have it there as well.
import Lean
open Lean Elab Command
initialize seen : IO.Ref (Array Name) ← IO.mkRef #[]
initialize
  let _ ← registerStatefulLinter (σ := Nat) (τ := Unit) 0 (post := fun stx n _ _ _ => do
    if stx.isOfKind ``Parser.Command.declaration then
      let name := stx[1][1][0].getId
      if name.toString.startsWith "k" then
        seen.modify (·.push name)
        return n + 1
    if stx.isOfKind ``Parser.Command.print then logInfoAt stx m!"{n} of {(← seen.get).size}"
    return n)
-- lsp-edits: first version
import AStateAndACell
-- lsp-edits: after the same edits
theorem a : 1 = 1 := rfl
theorem k1 : 2 = 2 := rfl
theorem b : 2 = 2 := rfl
#print b
theorem k2 : 3 = 3 := rfl
theorem c : 3 = 3 := rfl
#print c
theorem d : 3 = 3 := rfl
-- lsp-edits: next version
import AStateAndACell
-- lsp-edits: after the same edits
theorem a : 1 = 1 := by rfl
theorem k1 : 2 = 2 := rfl
theorem b : 2 = 2 := rfl
#print b
theorem k2 : 3 = 3 := rfl
theorem c : 3 = 3 := rfl
#print c
theorem d : 3 = 3 := rfl
-- lsp-edits: next version
import AStateAndACell
-- lsp-edits: after the same edits
theorem a : 1 = 1 := by rfl
theorem k : 1 = 1 := by rfl
theorem k1 : 2 = 2 := rfl
theorem b : 2 = 2 := rfl
#print b
theorem k2 : 3 = 3 := rfl
theorem c : 3 = 3 := rfl
#print c
theorem d : 3 = 3 := rfl
-- lsp-edits: next version
import AStateAndACell
-- lsp-edits: after the same edits
theorem a : 1 = 1 := by rfl
theorem k1 : 2 = 2 := rfl
theorem b : 2 = 2 := rfl
#print b
theorem c : 3 = 3 := rfl
#print c
theorem d : 3 = 3 := rfl
-- lsp-edits: next version
import AStateAndACell
-- lsp-edits: after the same edits
theorem a : 1 = 1 := by rfl
theorem k1 : 2 = 2 := rfl
theorem b : 2 = 2 := rfl
theorem c : 3 = 3 := rfl
theorem d : 3 = 3 := rfl
#print d
