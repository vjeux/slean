import Lean
open Lean Elab Command
run_cmd lintersRef.set #[]
run_cmd attributeMapRef.modify fun m => m.erase `simp
run_cmd persistentEnvExtensionsRef.modify fun a => a.take 5
run_cmd Elab.Command.commandElabAttribute.tableRef.set {}
run_cmd Elab.Tactic.tacticElabAttribute.tableRef.set {}
run_cmd inheritedTraceOptions.modify fun s => s.insert `Elab
