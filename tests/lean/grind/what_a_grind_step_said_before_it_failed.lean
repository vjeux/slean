import Lean
/-!
What a tactic of `grind`'s own monad said before it failed, where Lean catches the failure: `try`, `<|>` and `first` are by
`GrindTacticM`'s own `try`, which goes back to the state before; `all_goals` and what closes a goal are by `Grind.tryCatch`, which
doesn't.

spec 023 FR46: catch flavours.
-/
open Lean Elab Tactic Meta
/-- Says something, and then what `ends` does. -/
def saying (ends : Grind.GrindTacticM Unit) : Grind.GrindTacticM Unit := do
  logInfo "said"
  logErrorAt (← getRef) "an error of its own"
  ends
partial def goDeep : Grind.GrindTacticM Unit := withIncRecDepth goDeep
syntax "say_and_fail" : grind
syntax "say_and_close" : grind
syntax "say_and_stop" : grind
syntax "say_and_decline" : grind
syntax "say_and_go_deep" : grind
syntax "b_failing" : grind
@[grind_tactic grindSay_and_fail] def fails : Grind.GrindTactic := fun _ => saying (throwError "failed")
@[grind_tactic grindSay_and_close] def closes : Grind.GrindTactic := fun _ => saying (do (← Grind.getMainGoal).mvarId.admit; Grind.replaceMainGoal [])
@[grind_tactic grindSay_and_stop] def stops : Grind.GrindTactic := fun _ => saying throwAbortTactic
@[grind_tactic grindSay_and_decline] def declines : Grind.GrindTactic := fun _ => saying throwUnsupportedSyntax
@[grind_tactic grindSay_and_go_deep] def goesDeep : Grind.GrindTactic := fun _ => saying goDeep
@[grind_tactic grindB_failing] def b1 : Grind.GrindTactic := fun _ => saying (throwError "failed")
@[grind_tactic grindB_failing] def b2 : Grind.GrindTactic := fun _ => saying (throwError "failed, too")
variable (p q : Prop) (a b : Nat)
example : p → q := by grind => b_failing
example : p → q := by grind => say_and_go_deep
example : p → q := by grind => first (say_and_stop) (say_and_close)
example : p → q := by grind => first (say_and_go_deep) (say_and_close)
example : p → q := by grind => fail_if_success say_and_fail
example : p → q := by grind => (fail_if_success say_and_close); say_and_close
example : p ∨ q → a = b := by grind => cases_next <;> say_and_fail
example : p ∨ q → a = b := by grind => cases_next; all_goals say_and_fail
example : p ∨ q → a = b := by grind => cases_next; any_goals say_and_fail
example : p ∨ q → a = b := by grind => cases_next; any_goals say_and_close
example : p ∨ q → a = b := by
  grind =>
    cases_next
    · say_and_fail
    · say_and_close
example : p → q := by first | (grind => say_and_fail) | sorry
example : p → q := by try (grind => say_and_fail)
                      sorry
example : p → q := by grind => say_and_fail
example : p → q := by grind => say_and_close
example : p → q := by grind => say_and_stop
example : p → q := by grind => say_and_decline
example : p → q := by grind => first (say_and_fail) (say_and_close)
example : p → q := by grind => first (say_and_decline) (say_and_fail)
