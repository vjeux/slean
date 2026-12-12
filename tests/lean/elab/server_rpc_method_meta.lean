import Lean
open Lean Server

/-!
spec 001 FR3 (same declarations): `@[server_rpc_method]` adds the wrapper `<method>._rpc_wrapped`
and marks it `meta` before compiling it (`registerRpcProcedure`: `addDecl`, `markMeta`,
`compileDecl`). A module needs the mark for the wrapper to use `wrapRpcProcedure`, which it imports
as `meta` (Mathlib's `Mathlib.Tactic.Widget.StringDiagram` failed without it). The wrapper's type
and its `meta` mark are printed.
-/

@[server_rpc_method]
def rpcDouble (n : Nat) : RequestM (RequestTask Nat) :=
  RequestM.asTask (pure (2 * n))

run_meta do
  let env ← getEnv
  logInfo m!"type: {(env.find? `rpcDouble._rpc_wrapped).map (·.type)}"
  logInfo m!"meta: {isMarkedMeta env `rpcDouble._rpc_wrapped}"
