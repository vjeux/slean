import Lean
/-!
Interrupts are never caught by tactic code (Lean/Elab/Tactic/Basic.lean, Lean/CoreM.lean):
neither `try … catch` (`Tactic.tryCatchRestore`), nor `tryCatchRuntimeEx`, nor `first`'s
fallback, nor `evalTactic`'s fallback between alternatives. An interrupt reaching a command is
cancellation: it ends the command silently, so a message here would mean something caught it.

spec 023 FR42, FR46: internal exceptions other than unsupportedSyntax and abortTactic propagate at
once; no catch flavour catches an interrupt.
-/
open Lean Elab Tactic

elab "probe_interrupt" : tactic => do
  try
    throw (Exception.internal interruptExceptionId)
  catch _ =>
    logInfo "try/catch caught the interrupt"

elab "probe_interrupt_runtime" : tactic => do
  tryCatchRuntimeEx (throw (Exception.internal interruptExceptionId)) fun _ =>
    logInfo "tryCatchRuntimeEx caught the interrupt"

elab "probe_interrupt_observing" : tactic => do
  if (← observing? (throw (Exception.internal interruptExceptionId) : TacticM Unit)).isNone then
    logInfo "observing? caught the interrupt"

example : True := by
  probe_interrupt
  trivial

example : True := by
  probe_interrupt_runtime
  trivial

example : True := by
  probe_interrupt_observing
  trivial

example : True := by
  first
  | probe_interrupt
  | (run_tac logInfo "first fell back after the interrupt"); trivial

-- Two elaborators for one syntax kind: the most recent runs first and throws an interrupt, which
-- `evalTactic` must not treat as a failure to fall back from.
syntax (name := twoWays) "two_ways" : tactic

@[tactic twoWays] def twoWaysOld : Tactic := fun _ => do
  logInfo "evalTactic fell back after the interrupt"
  evalTactic (← `(tactic| trivial))

@[tactic twoWays] def twoWaysNew : Tactic := fun _ =>
  throw (Exception.internal interruptExceptionId)

example : True := by
  two_ways

-- A command after the interrupted ones still runs.
example : True := by
  run_tac logInfo "the next command runs"
  trivial
