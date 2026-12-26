-- lsp-edits: module EnablesIt
-- spec 043 FR31: an edited command can leave the same constants, and that nothing can be worked out of one of them
-- later.
import Lean
open Lean Elab Command Meta
/-- Whether anything can be worked out of `x`, in a definition's value: a command that says it in a message is
elaborated again for other reasons. -/
elab "are_enabled " y:ident x:ident : command => do
  let env ← getEnv
  elabCommand (← `(def $y : String := $(quote (toString (env.areRealizationsEnabledForConst x.getId)))))
elab "enabled_or_not " x:ident n:num : command => do
  if n.getNat == 5 then liftCoreM <| enableRealizationsForConst x.getId
/-- Adds a definition, without them. -/
elab "by_hand " x:ident : command => liftCoreM do
  addDecl (.defnDecl {
    name := x.getId, levelParams := [], type := mkConst ``Nat, value := mkNatLit 3
    hints := .regular 1, safety := .safe })
/-- `x.eq_1` or what's said in its place. -/
elab "its_equation " y:ident x:ident : command => do
  let said ← liftTermElabM do
    try return s!"{(← getUnfoldEqnFor? x.getId (nonRec := true))}"
    catch e => return ← e.toMessageData.toString
  elabCommand (← `(def $y : String := $(quote said)))
-- lsp-edits: first version
import EnablesIt
by_hand d
enabled_or_not d 5

theorem between : 1 + 1 = 2 := rfl
are_enabled said d
#eval said
its_equation equation d
#eval equation
theorem last (n : Nat) : n + 0 = n := rfl
-- lsp-edits: next version
import EnablesIt
by_hand d
enabled_or_not d 6

theorem between : 1 + 1 = 2 := rfl
are_enabled said d
#eval said
its_equation equation d
#eval equation
theorem last (n : Nat) : n + 0 = n := rfl
-- lsp-edits: next version
import EnablesIt
by_hand d
enabled_or_not d 5

theorem between : 1 + 1 = 2 := rfl
are_enabled said d
#eval said
its_equation equation d
#eval equation
theorem last (n : Nat) : n + 0 = n := rfl
