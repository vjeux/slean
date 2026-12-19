import Lean
/-!
`evalTactic`'s fallback (Lean/Elab/Tactic/Basic.lean): the macros of a syntax kind are tried
before its elaborators, the most recently declared first; a failure restores the state saved
before the attempt (info trees included) and moves on; when every attempt fails, the error of
the last one tried (the first declared, #3770) is rethrown. `[no_fallback]` stops at the first
error, `throwUnsupportedSyntax` declines without being reported, and an abort (`done` with goals
left) counts as a failure. `trace.Elab.tactic.backtrack` shows each failure.

spec 023 FR41, FR42, FR43: dispatch order, fallback and restore, the reported failure.
-/
open Lean Elab Tactic Meta

syntax "two_rules" : tactic
macro_rules | `(tactic| two_rules) => `(tactic| fail "the first rule declared")
macro_rules | `(tactic| two_rules) => `(tactic| fail "the second rule declared")

example : True := by
  two_rules

set_option trace.Elab.tactic.backtrack true in
example : True := by
  two_rules

-- A macro and an elaborator for the same kind: the macro runs first.
syntax "macro_then_elab" : tactic
macro_rules | `(tactic| macro_then_elab) => `(tactic| fail "the macro fails")
elab_rules : tactic | `(tactic| macro_then_elab) => do
  logInfo "the elaborator runs after the macro failed"
  evalTactic (← `(tactic| trivial))

example : True := by
  macro_then_elab

-- Elaborators: the most recent first; an unsupported-syntax decline is skipped silently.
syntax (name := three_elabs) "three_elabs" : tactic
@[tactic three_elabs] def threeElabsA : Tactic := fun _ => do
  logInfo "elaborator A (declared first) closes the goal"
  evalTactic (← `(tactic| trivial))
@[tactic three_elabs] def threeElabsB : Tactic := fun _ => do
  logInfo "elaborator B logs, then fails"
  throwError "elaborator B fails"
@[tactic three_elabs] def threeElabsC : Tactic := fun _ =>
  throwUnsupportedSyntax

example : True := by
  three_elabs

-- `[no_fallback]`: its error is final.
syntax (name := no_fallback_tac) "no_fallback_tac" : tactic
@[tactic no_fallback_tac] def noFallbackOther : Tactic := fun _ => do
  logInfo "never reached"
  evalTactic (← `(tactic| trivial))
@[tactic no_fallback_tac, no_fallback] def noFallbackFirst : Tactic := fun _ =>
  throwError "no fallback after this error"

example : True := by
  no_fallback_tac

-- An abort (unsolved goals reported by `done`) is a failure the next elaborator recovers from.
syntax (name := abort_then_ok) "abort_then_ok" : tactic
@[tactic abort_then_ok] def abortThenOkB : Tactic := fun _ => do
  evalTactic (← `(tactic| trivial))
@[tactic abort_then_ok] def abortThenOkA : Tactic := fun _ => do
  done

example : True := by
  abort_then_ok

-- Every elaborator declines: "unexpected syntax".
syntax (name := all_decline) "all_decline" : tactic
@[tactic all_decline] def allDecline : Tactic := fun _ => throwUnsupportedSyntax

example : True := by
  all_decline
  trivial

-- No elaborator at all.
syntax "not_implemented" : tactic

example : True := by
  not_implemented
