import Lean
open Lean Meta

/-!
spec 027 FR4: `mkConstWithFreshMVarLevels` on a constant the environment does not have throws
MetaM's unknown-constant error, whose message context carries the metavariable and local contexts
(MetaM's `addMessageContext`), not CoreM's empty ones. Check mode (`--rust-check Lean.Meta.Basic`)
compares the exception, context included.
-/

#eval show MetaM Unit from do
  let m ← mkFreshExprMVar (mkConst ``Nat)
  withLocalDeclD `x (mkConst ``Nat) fun x => do
    try
      discard <| mkConstWithFreshMVarLevels `noSuchConstant
    catch e =>
      logInfo m!"caught: {e.toMessageData} (with {x} and {m} in scope)"
