import Lean
/-!
The four ways tactic code catches exceptions (Lean/Elab/Tactic/Basic.lean), observed through the
messages a failed attempt leaves behind:
- `try ... catch` in `TacticM` is the `MonadExcept` instance `Tactic.tryCatchRestore`: the whole
  elaborator state saved before the attempt is restored before the handler runs (messages too);
- `Tactic.tryCatch` does not restore anything;
- neither catches a runtime exception (maximum recursion depth), `tryCatchRuntimeEx` does;
- `observing?`, `first`, `<|>` and `try` restore like `try ... catch`, and traces always survive.

spec 023 FR46, FR47: catch flavours and restore rules.
-/
open Lean Elab Tactic Meta

elab "restoring_catch" : tactic => do
  try
    logInfo "logged inside a restoring try"
    throwError "boom"
  catch _ =>
    logInfo "handler of the restoring try"

elab "plain_catch" : tactic => do
  Tactic.tryCatch
    (do logInfo "logged inside Tactic.tryCatch"; throwError "boom")
    (fun _ => logInfo "handler of Tactic.tryCatch")

elab "observing_catch" : tactic => do
  let r ← observing? (do logInfo "logged inside observing?"; throwError "boom" : TacticM Unit)
  logInfo m!"observing? returned none: {r.isNone}"

example : True := by
  restoring_catch
  plain_catch
  observing_catch
  trivial

-- Runtime exceptions go through `try ... catch`, `first` and `Tactic.tryCatch`.
elab "deep_recursion" : tactic => do
  let rec go : Nat → TacticM Unit
    | 0 => pure ()
    | n + 1 => withIncRecDepth (go n)
  go 10000

elab "runtime_caught" : tactic => do
  tryCatchRuntimeEx
    (do logInfo "before the deep recursion"; let rec go : Nat → TacticM Unit
          | 0 => pure ()
          | n + 1 => withIncRecDepth (go n)
        go 10000)
    (fun ex => do logInfo m!"tryCatchRuntimeEx caught: {ex.toMessageData}")

set_option maxRecDepth 200 in
example : True := by
  first | deep_recursion | trivial

set_option maxRecDepth 200 in
example : True := by
  try deep_recursion
  trivial

set_option maxRecDepth 200 in
example : True := by
  runtime_caught
  trivial

-- Traces survive a restore; messages do not.
elab "noisy_fail" : tactic => do
  trace[Meta.debug] "trace from the failing alternative"
  logInfo "message from the failing alternative"
  throwError "first alternative fails"

set_option trace.Meta.debug true in
example : True := by
  first
    | noisy_fail
    | (run_tac do logInfo "second alternative runs"); trivial
