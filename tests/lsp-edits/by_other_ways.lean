-- lsp-edits: module ByOtherWays
-- spec 043 FR39, FR41: a command changes the environment by one of Lean's functions that no step of the journal is for. What comes of it is in the environment, and nobody can do it again.
import Lean
open Lean Elab Command Meta
unsafe def lakesImpl (env : Environment) (c : ConstantInfo) : CoreM Environment := do
  let f ← evalConst (Environment → ConstantInfo → Environment) (mkPrivateNameCore `Lean.Environment `Lean.Environment.lakeAdd)
  return f env c
@[implemented_by lakesImpl] opaque lakes (env : Environment) (c : ConstantInfo) : CoreM Environment
def aConstant (n : Name) (k : Nat) : ConstantInfo := .thmInfo { name := n, levelParams := [], type := mkNatEq (mkNatLit k) (mkNatLit k), value := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Nat) (mkNatLit k) }
/-- A theorem that says what's so of the environment. -/
def notes (x : Ident) (says : String) : CommandElabM Unit := do elabCommand (← `(theorem $x : $(quote says) = $(quote says) := rfl))
elab "is_exporting " x:ident : command => do notes x s!"{(← getEnv).isExporting}"
elab "is_there " n:ident x:ident : command => do notes x s!"{(← getEnv).contains n.getId}"
elab "is_called " x:ident : command => do notes x s!"{(← getEnv).mainModule}"
elab "is_recording " x:ident : command => do notes x s!"{(← getEnv).isRecordingDeps}"
elab "adds " n:ident k:num : command => do setEnv (← liftCoreM (lakes (← getEnv) (aConstant n.getId k.getNat)))
-- lsp-edits: first version
import ByOtherWays
open Lean Elab Command
theorem edited : 1 + 1 = 2 := rfl
theorem before : 1 + 1 = 2 := rfl
run_cmd modifyEnv (·.setExporting true)
theorem between : 1 + 1 = 2 := rfl
is_exporting one
run_cmd modifyEnv (·.setExporting false)
is_exporting two
run_cmd modifyEnv (·.setMainModule `First)
theorem between_too : 1 + 1 = 2 := rfl
is_called three
run_cmd modifyEnv (·.setMainModule `m)
is_called four
adds fromLake 1
theorem between_as_well : 1 + 1 = 2 := rfl
is_there fromLake six
#check one
#check two
#check three
#check four
#check six
-- lsp-edits: next version
import ByOtherWays
open Lean Elab Command
theorem edited : 1 + 1 = 2 := by decide
theorem before : 1 + 1 = 2 := rfl
run_cmd modifyEnv (·.setExporting true)
theorem between : 1 + 1 = 2 := rfl
is_exporting one
run_cmd modifyEnv (·.setExporting false)
is_exporting two
run_cmd modifyEnv (·.setMainModule `First)
theorem between_too : 1 + 1 = 2 := rfl
is_called three
run_cmd modifyEnv (·.setMainModule `m)
is_called four
adds fromLake 1
theorem between_as_well : 1 + 1 = 2 := rfl
is_there fromLake six
#check one
#check two
#check three
#check four
#check six
-- lsp-edits: next version
import ByOtherWays
open Lean Elab Command
theorem edited : 1 + 1 = 2 := by decide
theorem before : 1 + 1 = 2 := rfl
run_cmd modifyEnv (·.setExporting false)
theorem between : 1 + 1 = 2 := rfl
is_exporting one
run_cmd modifyEnv (·.setExporting false)
is_exporting two
run_cmd modifyEnv (·.setMainModule `Second)
theorem between_too : 1 + 1 = 2 := rfl
is_called three
run_cmd modifyEnv (·.setMainModule `m)
is_called four
adds another 1
theorem between_as_well : 1 + 1 = 2 := rfl
is_there fromLake six
#check one
#check two
#check three
#check four
#check six
-- lsp-edits: next version
import ByOtherWays
open Lean Elab Command
theorem edited : 1 + 1 = 2 := rfl
theorem before : 1 + 1 = 2 := rfl
run_cmd modifyEnv (·.setExporting true)
theorem between : 1 + 1 = 2 := rfl
is_exporting one
run_cmd modifyEnv (·.setExporting false)
is_exporting two
run_cmd modifyEnv (·.setMainModule `First)
theorem between_too : 1 + 1 = 2 := rfl
is_called three
run_cmd modifyEnv (·.setMainModule `m)
is_called four
adds fromLake 1
theorem between_as_well : 1 + 1 = 2 := rfl
is_there fromLake six
#check one
#check two
#check three
#check four
#check six
