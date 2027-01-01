import Lean
-- A module linter is given all of the module's commands, and runs behind the last one's own linters, whether or not the commands are elaborated side by side.
open Lean Elab Command
run_cmd moduleLintersRef.modify (·.push {
  name := `counts
  run := fun cmds => do
    logInfo m!"{cmds.size} commands, {(cmds.filter (·.isOfKind ``Parser.Command.declaration)).size} of them declarations; the last one: {cmds.back!.getKind}" })
run_cmd lintersRef.modify (·.push {
  name := `ends
  run := fun stx => do if Parser.isTerminalCommand stx then logInfo "the end" })
theorem one : 1 = 1 := rfl
theorem two : 2 = 2 := rfl
run_cmd moduleLintersRef.modify (·.push { name := `fails, run := fun _ => throwError "a module linter that fails" })
