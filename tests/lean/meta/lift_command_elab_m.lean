import Lean
open Lean Elab Command

/-! spec 004 FR3 (meta-match batch 28): `liftCommandElabM` from `CoreM`, and `liftCoreM` (through
`runCore`) from `CommandElabM`: the command's environment changes kept, its messages carried over
(or, with `throwOnError`, its first error thrown), and the Core action's messages, traces and
environment folded back into the command state. -/

#eval show CoreM Unit from do
  liftCommandElabM (do elabCommand (← `(def liftedDef := 42)))
  IO.println s!"defined: {(← getEnv).contains `liftedDef}"

#eval show CoreM Unit from do
  try
    liftCommandElabM (do logError "boom")
  catch e => IO.println s!"caught: {← e.toMessageData.toString}"

#eval show CoreM Unit from do
  liftCommandElabM (throwOnError := false) (do logInfo "kept"; logError "kept error")

#eval show CommandElabM Unit from do
  liftCoreM (do logInfo "from core"; modifyEnv id)
  let r ← liftCoreM (pure (3 : Nat))
  logInfo m!"value: {r}"

#eval show CommandElabM Unit from do
  try
    liftCoreM (throwError "core failed" : CoreM Unit)
  catch e => logInfo m!"caught: {e.toMessageData}"

set_option trace.Meta.debug true in
#eval show CommandElabM Unit from do
  liftCoreM (do trace[Meta.debug] "a core trace")
