-- lsp-edits: module SaysIfOne
-- spec 043 FR39: a command that an edit has say something, and that does the same as before. The next edit is elsewhere: the command says it still.
import Lean
open Lean Elab Command
elab "says_if_one " x:ident : command => do
  let some (.defnInfo d) := (← getEnv).find? x.getId | throwError "it isn't there"
  if d.value.find? (·.isConstOf ``Nat.succ) |>.isSome then logInfo "it's one"
-- lsp-edits: first version
import SaysIfOne
def x : Nat := Nat.zero
theorem between : 1 = 1 := rfl
says_if_one x
theorem below : 2 = 2 := rfl
-- lsp-edits: next version
import SaysIfOne
def x : Nat := Nat.succ Nat.zero
theorem between : 1 = 1 := rfl
says_if_one x
theorem below : 2 = 2 := rfl
-- lsp-edits: next version
import SaysIfOne
def x : Nat := Nat.succ Nat.zero
theorem between : 1 = 1 := by rfl
says_if_one x
theorem below : 2 = 2 := rfl
-- lsp-edits: next version
import SaysIfOne
def x : Nat := Nat.zero
theorem between : 1 = 1 := by rfl
says_if_one x
theorem below : 2 = 2 := rfl
-- lsp-edits: next version
import SaysIfOne
def x : Nat := Nat.zero
theorem between : 1 = 1 := rfl
says_if_one x
theorem below : 2 = 2 := rfl
