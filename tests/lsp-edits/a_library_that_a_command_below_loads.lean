-- lsp-edits: module LoadsBelow
-- spec 043 FR42: a command below the edit loads a library, or tries to, by how long the edited proof is, and leaves nothing else. From there on nobody can say what a command of this process read.
import Lean
open Lean Elab Command
elab "loads_if_long " x:ident : command => do
  let some c := (← getEnv).find? x.getId | throwError "no {x}"
  if ((c.value? (allowOpaque := true)).map (·.sizeWithoutSharing) |>.getD 0) > 60 then
    try loadDynlib "/no-such-directory/lib.so" catch _ => pure ()
-- lsp-edits: first version
import LoadsBelow
theorem edited (a b : Nat) (h : a = b) : b = a := h.symm
theorem one : 1 = 1 := rfl
loads_if_long edited
theorem two : 2 = 2 := rfl
theorem three : 3 = 3 := rfl
-- lsp-edits: next version, spliced 4
import LoadsBelow
theorem edited (a b : Nat) (h : a = b) : b = a := (h.symm)
theorem one : 1 = 1 := rfl
loads_if_long edited
theorem two : 2 = 2 := rfl
theorem three : 3 = 3 := rfl
-- lsp-edits: next version, spliced 3
import LoadsBelow
theorem edited (a b : Nat) (h : a = b) : b = a := by omega
theorem one : 1 = 1 := rfl
loads_if_long edited
theorem two : 2 = 2 := rfl
theorem three : 3 = 3 := rfl
-- lsp-edits: next version, spliced 1
import LoadsBelow
theorem edited (a b : Nat) (h : a = b) : b = a := by simp [h]
theorem one : 1 = 1 := rfl
loads_if_long edited
theorem two : 2 = 2 := rfl
theorem three : 3 = 3 := rfl
