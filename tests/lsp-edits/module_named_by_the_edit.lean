import Lean
-- spec 043 FR6: an edited command that gives the module another name.
open Lean Elab Command

run_cmd modifyEnv (·.setMainModule `First)

theorem unrelated : 1 + 1 = 2 := rfl

run_cmd logInfo m!"{(← getEnv).mainModule}"
-- lsp-edits: next version
import Lean
-- spec 043 FR6: an edited command that gives the module another name.
open Lean Elab Command

run_cmd modifyEnv (·.setMainModule `Second)

theorem unrelated : 1 + 1 = 2 := rfl

run_cmd logInfo m!"{(← getEnv).mainModule}"
-- lsp-edits: next version
import Lean
-- spec 043 FR6: an edited command that gives the module another name.
open Lean Elab Command

run_cmd modifyEnv (·.setMainModule `First)

theorem unrelated : 1 + 1 = 2 := rfl

run_cmd logInfo m!"{(← getEnv).mainModule}"
