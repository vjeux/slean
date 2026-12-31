-- lsp-edits: module ShowsToOthers
module
-- spec 043 FR39: a command of a `module` leaves the environment as others will see it, or takes that back. The commands below it go by that.
public import Lean
open Lean Elab Command
public section
elab "is_exporting " x:ident : command => do
  let says := s!"{(← getEnv).isExporting}"
  elabCommand (← `(theorem $x : $(quote says) = $(quote says) := rfl))
-- lsp-edits: first version
module
import ShowsToOthers
import Lean
open Lean Elab Command
theorem edited : 1 + 1 = 2 := rfl
theorem before : 1 + 1 = 2 := rfl
run_cmd modifyEnv (·.setExporting true)
theorem between : 1 + 1 = 2 := rfl
is_exporting one
theorem between_too : 1 + 1 = 2 := rfl
run_cmd modifyEnv (·.setExporting false)
is_exporting two
#check one
#check two
-- lsp-edits: next version
module
import ShowsToOthers
import Lean
open Lean Elab Command
theorem edited : 1 + 1 = 2 := by decide
theorem before : 1 + 1 = 2 := rfl
run_cmd modifyEnv (·.setExporting true)
theorem between : 1 + 1 = 2 := rfl
is_exporting one
theorem between_too : 1 + 1 = 2 := rfl
run_cmd modifyEnv (·.setExporting false)
is_exporting two
#check one
#check two
-- lsp-edits: next version
module
import ShowsToOthers
import Lean
open Lean Elab Command
theorem edited : 1 + 1 = 2 := by decide
theorem before : 1 + 1 = 2 := rfl
run_cmd modifyEnv (·.setExporting false)
theorem between : 1 + 1 = 2 := rfl
is_exporting one
theorem between_too : 1 + 1 = 2 := rfl
run_cmd modifyEnv (·.setExporting false)
is_exporting two
#check one
#check two
-- lsp-edits: next version
module
import ShowsToOthers
import Lean
open Lean Elab Command
theorem edited : 1 + 1 = 2 := rfl
theorem before : 1 + 1 = 2 := rfl
run_cmd modifyEnv (·.setExporting true)
theorem between : 1 + 1 = 2 := rfl
is_exporting one
theorem between_too : 1 + 1 = 2 := rfl
run_cmd modifyEnv (·.setExporting false)
is_exporting two
#check one
#check two
