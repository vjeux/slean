import Lean.Server.Test.Cancel

/-!
spec 021 FR19: `evalTactic` running a non-builtin tactic elaborator (here `wait_for_sync`, from
`Lean.Server.Test.Cancel`) records its module through `TacticM`'s `modifyEnv`. That is MetaM's
`modifyEnv`, which also resets the Meta cache, so the second `inferInstance` below synthesizes the
instance again. A port that recorded the module with Core's `modifyEnv` kept the cache and drew
fewer fresh names afterwards (the Mathlib canary's `.olean.private` shift in
`Mathlib.Algebra.FreeAlgebra`, after Mathlib's `on_goal`). The fresh name printed at the end shows
the count.
-/

open Lean Lean.Server.Test.Cancel

#eval resolveSyncPromise "go"

example : True := by
  have : Inhabited Nat := inferInstance
  wait_for_sync "go"
  have : Inhabited Nat := inferInstance
  trivial

#eval show Lean.Elab.Command.CommandElabM Unit from do
  logInfo m!"{← Lean.Elab.Command.liftCoreM Lean.mkFreshId}"
