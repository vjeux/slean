-- lsp-edits: module LooksAtOneOrTwo
-- spec 043 FR39: a command looks at one definition and, by what that says, at another one. After the first edit it looks at both and does what it did. The next edit changes the second one, and the command
-- has to run, though it had never looked at that when it was elaborated first.
import Lean
open Lean Elab Command
def isOne (n : Name) : CommandElabM Bool := do
  let some (.defnInfo d) := (← getEnv).find? n | return false
  return d.value.find? (·.isConstOf ``Nat.succ) |>.isSome
elab "marks " z:ident " by " x:ident y:ident : command => do
  if (← isOne x.getId) then
    if (← isOne y.getId) then
      liftCoreM <| addDecl <| .thmDecl { name := z.getId, levelParams := [], type := mkConst ``True, value := mkConst ``True.intro }
-- lsp-edits: first version
import LooksAtOneOrTwo
def x : Nat := Nat.zero
def y : Nat := Nat.zero
theorem between : 1 = 1 := rfl
marks z by x y
theorem below : 2 = 2 := rfl
-- lsp-edits: next version
import LooksAtOneOrTwo
def x : Nat := Nat.succ Nat.zero
def y : Nat := Nat.zero
theorem between : 1 = 1 := rfl
marks z by x y
theorem below : 2 = 2 := rfl
-- lsp-edits: next version
import LooksAtOneOrTwo
def x : Nat := Nat.succ Nat.zero
def y : Nat := Nat.succ Nat.zero
theorem between : 1 = 1 := rfl
marks z by x y
theorem below : 2 = 2 := rfl
