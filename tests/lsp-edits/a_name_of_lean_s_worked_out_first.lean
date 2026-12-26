-- lsp-edits: module WorkedOutFirst
-- spec 043 FR31: a program can work an equation of its own out under the name that Lean would work one out under.
-- Whoever asks later is given that, also where they had asked first before the edit.
import Lean
open Lean Elab Command Meta
def define (x : Name) (n : Nat) : CoreM Unit := addDecl (.defnDecl {
  name := x, levelParams := [], type := mkConst ``Nat, value := mkNatLit n, hints := .regular 1, safety := .safe })
/-- `x.eq_1` as `x = 3`, or as nothing that rewrites. -/
def anEquation (x : Name) (n : Nat) : MetaM Unit := realizeConst x (x ++ `eq_1) do
  let c := mkConst x
  let (type, value) ← if n == 5 then pure (← mkEq c (mkNatLit 3), ← mkEqRefl c)
    else pure (mkConst ``True, mkConst ``True.intro)
  addDecl (.thmDecl { name := x ++ `eq_1, levelParams := [], type, value })
elab "new_and_worked_out " x:ident n:num : command => do
  liftCoreM do define x.getId 3; enableRealizationsForConst x.getId
  if n.getNat != 0 then
    let env ← getEnv
    liftTermElabM (anEquation x.getId n.getNat)
    setEnv env
-- lsp-edits: first version
import WorkedOutFirst
new_and_worked_out d 5

theorem between : 1 + 1 = 2 := rfl
theorem it_is : d = 3 := by rw [d.eq_1]
theorem last (n : Nat) : n + 0 = n := rfl
-- lsp-edits: next version
import WorkedOutFirst
new_and_worked_out d 6

theorem between : 1 + 1 = 2 := rfl
theorem it_is : d = 3 := by rw [d.eq_1]
theorem last (n : Nat) : n + 0 = n := rfl
-- lsp-edits: next version
import WorkedOutFirst
new_and_worked_out d 0

theorem between : 1 + 1 = 2 := rfl
theorem it_is : d = 3 := by rw [d.eq_1]
theorem last (n : Nat) : n + 0 = n := rfl
-- lsp-edits: next version
import WorkedOutFirst
new_and_worked_out d 6

theorem between : 1 + 1 = 2 := rfl
theorem it_is : d = 3 := by rw [d.eq_1]
theorem last (n : Nat) : n + 0 = n := rfl
-- lsp-edits: next version
import WorkedOutFirst
new_and_worked_out d 0

theorem between : 1 + 1 = 2 := rfl
theorem it_is : d = 3 := by rw [d.eq_1]
theorem last (n : Nat) : n + 0 = n := rfl
-- lsp-edits: next version
import WorkedOutFirst
new_and_worked_out d 5

theorem between : 1 + 1 = 2 := rfl
theorem it_is : d = 3 := by rw [d.eq_1]
theorem last (n : Nat) : n + 0 = n := rfl
