-- lsp-edits: module ChangesOutside
-- A command or a linter that changes something outside Lean does it once a build, whatever else becomes of that: here each adds a line to a file, and another command of the build says how many there are.
import Lean
open Lean Elab Command
def file : System.FilePath := "../lines.txt"
def adds : IO Unit := do
  let h ← IO.FS.Handle.mk file .append
  h.putStrLn "a line"
def addsOnce : Linter where
  name := `addsOnce
  run := fun stx => do
    if stx.getKind == ``Parser.Command.declaration && (← getEnv).contains `flag && stx[1][1][0].getId == `a2 then adds
initialize addLinter addsOnce
elab "begins" : command => do if ← file.pathExists then IO.FS.removeFile file
elab "adds_a_line" : command => adds
elab "how_many" : command => do
  let lines ← if ← file.pathExists then IO.FS.lines file else pure #[]
  logInfo m!"{lines.size}"
-- lsp-edits: first version
import ChangesOutside
-- lsp-edits: after the same edits
begins
theorem flagg : 1 = 1 := rfl
theorem a1 (a b : Nat) : a + b = b + a := by omega
theorem a2 (a b : Nat) : a + b = b + a := by omega
theorem a3 (a b : Nat) : a + b = b + a := by omega
-- lsp-edits: next version
import ChangesOutside
-- lsp-edits: after the same edits
begins
theorem flagg : 1 = 1 := rfl
theorem a1 (a b : Nat) : a + b = b + a := Nat.add_comm a b
theorem a2 (a b : Nat) : a + b = b + a := by omega
theorem a3 (a b : Nat) : a + b = b + a := by omega
adds_a_line
adds_a_line
how_many
-- lsp-edits: next version
import ChangesOutside
-- lsp-edits: after the same edits
begins
theorem flagg : 1 = 1 := rfl
theorem a1 (a b : Nat) : a + b = b + a := by omega
theorem a2 (a b : Nat) : a + b = b + a := by omega
theorem a3 (a b : Nat) : a + b = b + a := by omega
adds_a_line
adds_a_line
how_many
-- lsp-edits: next version
import ChangesOutside
-- lsp-edits: after the same edits
theorem flagg : 1 = 1 := rfl
theorem a1 (a b : Nat) : a + b = b + a := by omega
theorem a2 (a b : Nat) : a + b = b + a := by omega
theorem a3 (a b : Nat) : a + b = b + a := by omega
-- lsp-edits: next version
import ChangesOutside
-- lsp-edits: after the same edits
theorem flag : 1 = 1 := rfl
theorem a1 (a b : Nat) : a + b = b + a := by omega
theorem a2 (a b : Nat) : a + b = b + a := by omega
theorem a3 (a b : Nat) : a + b = b + a := by omega
