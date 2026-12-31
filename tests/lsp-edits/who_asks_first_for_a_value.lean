-- lsp-edits: module WorksOutAValue
-- A program has a value worked out for one of the imports' constants and for one of the file's, by a number that it's given (`realizeValue`): whoever asks first decides, and a later command is given that value.
import Lean
open Lean Elab Command Meta
structure Value where
  n : Nat
  deriving TypeName
structure Key where
  n : Name
  deriving BEq, Hashable, TypeName
elab "value_of " f:ident n:num x:ident : command => do
  let v ← liftTermElabM do realizeValue f.getId (Key.mk f.getId) do return Value.mk n.getNat
  elabCommand (← `(theorem $x : $(quote v.n) = $(quote v.n) := rfl))
-- lsp-edits: first version
import WorksOutAValue
-- lsp-edits: after the same edits
def f (n : Nat) : Nat := n + 1
theorem between : 1 = 1 := rfl
value_of Nat.succ 1 one
value_of f 1 two
theorem between2 : 1 = 1 := rfl
value_of Nat.succ 3 three
value_of f 3 four
theorem below : 2 = 2 := rfl
#print three
#print four
-- lsp-edits: next version
import WorksOutAValue
-- lsp-edits: after the same edits
def f (n : Nat) : Nat := n + 1
theorem between : 1 = 1 := rfl
value_of Nat.succ 2 one
value_of f 2 two
theorem between2 : 1 = 1 := rfl
value_of Nat.succ 3 three
value_of f 3 four
theorem below : 2 = 2 := rfl
#print three
#print four
-- lsp-edits: next version
import WorksOutAValue
-- lsp-edits: after the same edits
def f (n : Nat) : Nat := n + 1
theorem between : 1 = 1 := rfl
theorem between2 : 1 = 1 := rfl
value_of Nat.succ 3 three
value_of f 3 four
theorem below : 2 = 2 := rfl
#print three
#print four
