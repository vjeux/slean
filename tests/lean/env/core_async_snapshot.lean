import Lean
open Lean Elab Tactic

/-!
`Core.wrapAsyncAsSnapshot`'s isolated action in Rust (spec 021 FR21): what a proof elaborated
asynchronously logs or prints is reported through its snapshot, its output captured by the
isolated streams.
-/

set_option Elab.async true

theorem logs : True := by
  run_tac logInfo "logged inside the proof"
  trivial

theorem prints : True := by
  run_tac (IO.println "printed inside the proof" : IO Unit)
  trivial

theorem fails : 1 = 2 := by
  run_tac logWarning "a warning before the failure"
  rfl
