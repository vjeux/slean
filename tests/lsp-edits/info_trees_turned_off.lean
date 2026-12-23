import Lean
-- spec 043 FR6: the edited command turns info trees on or off for the commands below it, and changes nothing else.
open Lean Elab Command

run_cmd modify fun s => { s with infoState.enabled := true }

theorem unrelated : 1 + 1 = 2 := rfl

run_cmd logInfo m!"kept: {(← get).infoState.enabled}"
-- lsp-edits: next version
import Lean
-- spec 043 FR6: the edited command turns info trees on or off for the commands below it, and changes nothing else.
open Lean Elab Command

run_cmd modify fun s => { s with infoState.enabled := false }

theorem unrelated : 1 + 1 = 2 := rfl

run_cmd logInfo m!"kept: {(← get).infoState.enabled}"
-- lsp-edits: next version
import Lean
-- spec 043 FR6: the edited command turns info trees on or off for the commands below it, and changes nothing else.
open Lean Elab Command

run_cmd modify fun s => { s with infoState.enabled := true }

theorem unrelated : 1 + 1 = 2 := rfl

run_cmd logInfo m!"kept: {(← get).infoState.enabled}"
