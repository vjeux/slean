-- lsp-edits: module Branches
-- spec 043 FR31: a proof is made on a branch of its own, and Lean keeps with the theorem what the proof left there. A
-- command below asks for it by the theorem's name: another proof can leave something else, though the states of the
-- file and what the theorem says are the same.
import Lean
open Lean Elab Command Tactic

initialize onBranch : EnvExtension Nat ← registerEnvExtension (pure 0) (asyncMode := .async .asyncEnv)
initialize byName : MapDeclarationExtension Nat ← mkMapDeclarationExtension (asyncMode := .async .asyncEnv)
/-- For this branch alone, for what follows the theorem too, and by the theorem's name. -/
elab "leaves_here " n:num : tactic =>
  modifyEnv (onBranch.modifyState (asyncMode := .local) · fun _ => n.getNat)
elab "leaves_for_all " n:num : tactic => do
  let some name ← Term.getDeclName? | return
  modifyEnv (onBranch.modifyState (asyncDecl := name) · fun _ => n.getNat)
elab "leaves_by_name " n:num : tactic => do
  let some name ← Term.getDeclName? | return
  modifyEnv (byName.insert · name n.getNat)
/-- Definitions of what's found there: a command that says it in a message is elaborated again for other reasons. -/
elab "defines_from " x:ident : command => do
  let env ← getEnv
  let define (name : String) (n : Nat) := do
    elabCommand (← `(def $(mkIdent (x.getId ++ .mkSimple name)) : Nat := $(quote n)))
  define "left" (onBranch.getState (asyncDecl := x.getId) env)
  define "named" ((byName.find? env x.getId).getD 0)
-- lsp-edits: first version
import Branches
theorem above : 1 + 1 = 2 := by
  leaves_here 5
  rfl
theorem between : 1 + 1 = 2 := rfl
defines_from above
theorem left_is : above.left = 5 := rfl
theorem named_is : above.named = 0 := rfl
theorem last (n : Nat) : n + 0 = n := rfl
-- lsp-edits: next version
import Branches
theorem above : 1 + 1 = 2 := by
  leaves_here 6
  rfl
theorem between : 1 + 1 = 2 := rfl
defines_from above
theorem left_is : above.left = 5 := rfl
theorem named_is : above.named = 0 := rfl
theorem last (n : Nat) : n + 0 = n := rfl
-- lsp-edits: next version
import Branches
theorem above : 1 + 1 = 2 := by
  leaves_here 6
  exact rfl
theorem between : 1 + 1 = 2 := rfl
defines_from above
theorem left_is : above.left = 5 := rfl
theorem named_is : above.named = 0 := rfl
theorem last (n : Nat) : n + 0 = n := rfl
-- lsp-edits: next version
import Branches
theorem above : 1 + 1 = 2 := by
  leaves_here 5
  exact rfl
theorem between : 1 + 1 = 2 := rfl
defines_from above
theorem left_is : above.left = 5 := rfl
theorem named_is : above.named = 0 := rfl
theorem last (n : Nat) : n + 0 = n := rfl
-- lsp-edits: next version
import Branches
theorem above : 1 + 1 = 2 := by
  leaves_for_all 5
  exact rfl
theorem between : 1 + 1 = 2 := rfl
defines_from above
theorem left_is : above.left = 5 := rfl
theorem named_is : above.named = 0 := rfl
theorem last (n : Nat) : n + 0 = n := rfl
-- lsp-edits: next version
import Branches
theorem above : 1 + 1 = 2 := by
  leaves_by_name 5
  exact rfl
theorem between : 1 + 1 = 2 := rfl
defines_from above
theorem left_is : above.left = 5 := rfl
theorem named_is : above.named = 0 := rfl
theorem last (n : Nat) : n + 0 = n := rfl
-- lsp-edits: next version
import Branches
theorem above : 1 + 1 = 2 := by
  leaves_by_name 6
  exact rfl
theorem between : 1 + 1 = 2 := rfl
defines_from above
theorem left_is : above.left = 5 := rfl
theorem named_is : above.named = 0 := rfl
theorem last (n : Nat) : n + 0 = n := rfl
-- lsp-edits: next version
import Branches
theorem above : 1 + 1 = 2 := by
  leaves_here 5
  rfl
theorem between : 1 + 1 = 2 := rfl
defines_from above
theorem left_is : above.left = 5 := rfl
theorem named_is : above.named = 0 := rfl
theorem last (n : Nat) : n + 0 = n := rfl
