-- lsp-edits: module GoesByAConstant
-- spec 043 FR21, FR39: what a stateful linter hands on goes by a definition of the file's: so an edit of that one changes it for each command below, none of which reads the definition itself. And one goes by what the command
-- has said, by an error above, and by the line that the command stands on.
import Lean
open Lean Elab Command
structure Knows where
  size : Nat := 0
  said : Nat := 0
  line : Nat := 0
initialize
  let _ ← registerStatefulLinter (σ := Knows) (τ := Unit) {} (post := fun stx knows _ _ _ => do
    if stx.isOfKind ``Parser.Command.print then logInfoAt stx m!"{knows.size}, {knows.said}, {knows.line}"
    let mut knows := knows
    if let some (.defnInfo info) := (← getEnv).find? `size then
      if let some n := info.value.rawNatLit? <|> info.value.nat? then knows := { knows with size := n }
    knows := { knows with said := knows.said + (← get).messages.toList.length }
    if stx.isOfKind ``Parser.Command.end then
      let map ← getFileMap
      knows := { knows with line := (map.toPosition (stx.getPos?.getD 0)).line }
    return knows)
-- lsp-edits: first version
import GoesByAConstant
def size : Nat := 3
section
theorem a : 1 = 1 := rfl
end
theorem b : 2 = 2 := rfl
#print b
theorem c : 3 = 3 := rfl
#print c
-- lsp-edits: next version
import GoesByAConstant
def size : Nat := 4
section
theorem a : 1 = 1 := rfl
end
theorem b : 2 = 2 := rfl
#print b
theorem c : 3 = 3 := rfl
#print c
-- lsp-edits: next version
import GoesByAConstant
def size : Nat := 4

section
theorem a : 1 = 1 := rfl
end
theorem b : 2 = 2 := rfl
#print b
theorem c : 3 = 3 := rfl
#print c
-- lsp-edits: next version
import GoesByAConstant
def size : Nat := 4

section
theorem a : 1 = 1 := rfl
end
theorem b : 2 = 2 := 5
#print b
theorem c : 3 = 3 := rfl
#print c
-- lsp-edits: next version
import GoesByAConstant
def size : Nat := 4

section
theorem a : 1 = 1 := rfl
end
theorem b : 2 = 2 := rfl
#print b
theorem c : 3 = 3 := rfl
#print axioms c
#print c
-- lsp-edits: next version
import GoesByAConstant
theorem before : 1 = 1 := rfl
section
theorem a : 1 = 1 := rfl
end
theorem b : 2 = 2 := rfl
#print b
theorem c : 3 = 3 := rfl
#print c
