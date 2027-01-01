-- lsp-edits: module SaysAPanic
-- spec 043 FR39: a program's table whose entries are written once, and a panic where one is there already; a tactic that says one, in a proof, which a task elaborates. What a command of the file says is heard, once each time, and nothing that slean does beside them to see what an edit changes.
import Lean
open Lean Elab Command Meta
initialize once : SimplePersistentEnvExtension (Name × Nat) (NameMap Nat) ← registerSimplePersistentEnvExtension { addEntryFn := fun s (n, v) => s.insert n v, addImportedFn := fun _ => {} }
def put (n : Name) (v : Nat) (env : Environment) : Environment := once.modifyState env fun s => if s.contains n then panic! s!"twice: {n}" else s.insert n v
elab "once " n:ident v:num : command => modifyEnv (put n.getId v.getNat)
elab "if_new " n:ident v:num : command => do if (once.getState (← getEnv)).contains n.getId then logInfo m!"there already" else modifyEnv (put n.getId v.getNat)
elab "how_many" : command => do logInfo m!"{(once.getState (← getEnv)).toList.length}"
elab "says_one_and_goes_on" : tactic => do let n : Nat := if (← getEnv).contains `nothing then 1 else panic! "in a proof"; if n == 7 then throwError "no"
-- lsp-edits: first version
import SaysAPanic
theorem edited : 1 + 1 = 2 := rfl
theorem with_a_panic (a b : Nat) : a + b = b + a := by
  says_one_and_goes_on
  omega
theorem between : 2 + 1 = 3 := rfl
if_new a 1
how_many
theorem last : 4 = 4 := rfl
-- lsp-edits: next version
import SaysAPanic
theorem edited : 1 + 1 = 2 := rfl
if_new a 2
theorem with_a_panic (a b : Nat) : a + b = b + a := by
  says_one_and_goes_on
  omega
theorem between : 2 + 1 = 3 := rfl
if_new a 1
how_many
theorem last : 4 = 4 := rfl
-- lsp-edits: next version
import SaysAPanic
theorem edited : 1 + 1 = 2 := rfl
if_new a 2
theorem with_a_panic (a b : Nat) : a + b = b + a := by
  says_one_and_goes_on
  omega
theorem between : 2 + 1 = 3 := rfl
if_new a 3
how_many
theorem last : 4 = 4 := rfl
-- lsp-edits: next version
import SaysAPanic
theorem edited : 1 + 1 = 2 := rfl
theorem with_a_panic (a b : Nat) : a + b = b + a := by
  says_one_and_goes_on
  omega
theorem between : 2 + 1 = 3 := rfl
if_new a 3
how_many
theorem last : 4 = 4 := rfl
-- lsp-edits: next version
import SaysAPanic
theorem edited : 1 + 1 = 2 := rfl
theorem with_a_panic (a b : Nat) : a + b = b + a := by
  says_one_and_goes_on
  omega
theorem between : 2 + 1 = 3 := rfl
once a 1
how_many
theorem last : 4 = 4 := rfl
-- lsp-edits: next version
import SaysAPanic
theorem edited : 1 + 1 = 2 := rfl
once a 2
theorem with_a_panic (a b : Nat) : a + b = b + a := by
  says_one_and_goes_on
  omega
theorem between : 2 + 1 = 3 := rfl
once a 1
how_many
theorem last : 4 = 4 := rfl
-- lsp-edits: next version
import SaysAPanic
theorem edited : 1 + 1 = 2 := rfl
once a 2
theorem with_a_panic (a b : Nat) : a + b = b + a := by
  says_one_and_goes_on
  omega
theorem between : 2 + 1 = 3 := rfl
once a 3
how_many
theorem last : 4 = 4 := rfl
-- lsp-edits: next version
import SaysAPanic
theorem edited : 1 + 1 = 2 := rfl
theorem with_a_panic (a b : Nat) : a + b = b + a := by
  says_one_and_goes_on
  omega
theorem between : 2 + 1 = 3 := rfl
once a 3
how_many
theorem last : 4 = 4 := rfl
