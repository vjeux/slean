-- lsp-edits: module OneName
-- spec 043 FR39: a function makes two linters, which both have its name, and both count in one cell; another one counts once more at some commands. Who is the twenty-third says so (they count at the
-- file's end, too): there's one only where a command has that other one count and nobody's count is lost, whatever their order. It's said at the beginning of the file, for it can be any of them.
-- (With one more above it, a command's first linter finds what its second one had found before.)
import Lean
open Lean Elab Command
initialize counts : IO.Ref Nat ← IO.mkRef 0
def count_up : CommandElabM Unit := do
  let n ← counts.modifyGet fun n => (n, n + 1)
  if n == 22 then logInfoAt (Syntax.atom (.synthetic ⟨0⟩ ⟨1⟩) "") m!"twenty-three"
def says_at (_ : Nat) : Linter where
  run := fun _ => count_up
initialize addLinter (says_at 1)
initialize addLinter (says_at 2)
initialize addLinter {
  run := fun stx => do if (stx.find? fun s => s.isIdent && Name.isPrefixOf `more s.getId).isSome then count_up
  name := `more }
-- lsp-edits: first version
import OneName
-- lsp-edits: after the same edits
theorem a : 1 = 1 := rfl
theorem b : 1 = 1 := rfl
theorem c : 1 = 1 := rfl
theorem d : 1 = 1 := rfl
theorem e : 1 = 1 := rfl
theorem f : 1 = 1 := rfl
theorem g : 1 = 1 := rfl
theorem h : 1 = 1 := rfl
theorem i : 1 = 1 := rfl
theorem j : 1 = 1 := rfl
-- lsp-edits: next version
import OneName
-- lsp-edits: after the same edits
theorem a : 1 = 1 := rfl
theorem more : 1 = 1 := rfl
theorem c : 1 = 1 := rfl
theorem d : 1 = 1 := rfl
theorem e : 1 = 1 := rfl
theorem f : 1 = 1 := rfl
theorem g : 1 = 1 := rfl
theorem h : 1 = 1 := rfl
theorem i : 1 = 1 := rfl
theorem j : 1 = 1 := rfl
-- lsp-edits: next version
import OneName
-- lsp-edits: after the same edits
theorem a : 1 = 1 := rfl
theorem more : 1 = 1 := rfl
theorem c : 1 = 1 := rfl
theorem more.too : 1 = 1 := rfl
theorem e : 1 = 1 := rfl
theorem f : 1 = 1 := rfl
theorem g : 1 = 1 := rfl
theorem h : 1 = 1 := rfl
theorem i : 1 = 1 := rfl
theorem j : 1 = 1 := rfl
-- lsp-edits: next version
import OneName
-- lsp-edits: after the same edits
theorem a : 1 = 1 := rfl
theorem b : 1 = 1 := rfl
theorem c : 1 = 1 := rfl
theorem more.too : 1 = 1 := rfl
theorem e : 1 = 1 := rfl
theorem f : 1 = 1 := rfl
theorem g : 1 = 1 := rfl
theorem h : 1 = 1 := rfl
theorem i : 1 = 1 := rfl
theorem j : 1 = 1 := rfl
