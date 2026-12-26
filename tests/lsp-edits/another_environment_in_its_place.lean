-- lsp-edits: module AnotherHeader
-- spec 043 FR31: a command can put another environment in the place of the one that it began in: one made of the
-- kernel's has nothing of what the import worked out, and no public side of its own.
import Lean
open Lean Elab Command Meta
/-- A kernel environment of the constants alone, without extensions' states, and back. -/
elab "through_the_kernel " n:num : command => do
  if n.getNat == 5 then
    let env ← getEnv
    setEnv (Environment.ofKernelEnv env.toKernelEnv)
elab "says " y:ident : command => do
  let env ← getEnv
  let said ← liftTermElabM do
    try
      let some e ← getUnfoldEqnFor? ``Nat.add (nonRec := true) | return "none"
      return s!"{e}"
    catch e => return ← e.toMessageData.toString
  elabCommand (← `(def $y : String := $(quote (s!"{said} {env.toKernelEnv.quotInit}"))))
-- lsp-edits: first version
import AnotherHeader
through_the_kernel 5

theorem between : 1 + 1 = 2 := rfl
says said
#eval said
theorem last (n : Nat) : n + 0 = n := rfl
-- lsp-edits: next version
import AnotherHeader
through_the_kernel 6

theorem between : 1 + 1 = 2 := rfl
says said
#eval said
theorem last (n : Nat) : n + 0 = n := rfl
