import Lean
import Std.Tactic.Do
/-!
What a tactic said before it failed, where Lean catches the failure and then goes on with the same one or tries something else.

- Two macros with one syntax make a `choice`, whose alternatives are tried in turn until one takes the syntax. `catchInternalId` is by
  `TacticM`'s own `try`, which goes back to the state before, whatever comes of the exception. So one that takes the syntax and fails ends
  the `choice`, and its error alone is told, nothing that it said before.
- `mspec` tells a trace and goes on with the same error, but by `catch e : Exception`, which is by the monads under `TacticM`, and these
  take nothing back: what the term said stays.
- An argument of `mspecialize` is tried as a proof of the hypothesis' premise, and, where that fails, as what a `∀` asks for. That's in
  `OptionT TacticM`, whose `try` is by the monads under it, too: all that was said stays.

spec 023 FR46: catch flavours.
-/
open Lean Elab Tactic Meta

/-- Says something, and then what `ends` does. -/
def saying (ends : TacticM Unit) : TacticM Unit := do
  logInfo "said"
  logErrorAt (← getRef) "an error of its own"
  ends

elab "say_and_fail" : tactic => saying (throwError "failed")
elab "say_and_close" : tactic => saying (do (← getMainGoal).assign (mkConst ``True.intro))
elab "say_and_stop" : tactic => saying throwAbortTactic
elab "say_and_decline" : tactic => saying throwUnsupportedSyntax
partial def goDeep : TacticM Unit := withIncRecDepth goDeep
elab "say_and_go_deep" : tactic => saying goDeep

-- Two alternatives alike, each with a body that ends in another way.
macro "a_unknown " : tactic => `(tactic| cases nothing)
macro "a_unknown " : tactic => `(tactic| cases nothing)
macro "a_have " : tactic => `(tactic| (have := nothing))
macro "a_have " : tactic => `(tactic| (have := nothing))
macro "a_failing " : tactic => `(tactic| say_and_fail)
macro "a_failing " : tactic => `(tactic| say_and_fail)
macro "a_closing " : tactic => `(tactic| say_and_close)
macro "a_closing " : tactic => `(tactic| say_and_close)
macro "a_stopping " : tactic => `(tactic| say_and_stop)
macro "a_stopping " : tactic => `(tactic| say_and_stop)
macro "a_declining " : tactic => `(tactic| say_and_decline)
macro "a_declining " : tactic => `(tactic| say_and_decline)
macro "a_deep " : tactic => `(tactic| say_and_go_deep)
macro "a_deep " : tactic => `(tactic| say_and_go_deep)
macro "a_done " : tactic => `(tactic| done)
macro "a_done " : tactic => `(tactic| done)
-- The first declines, the second takes it; and the other way round.
macro "a_second " : tactic => `(tactic| say_and_close)
macro "a_second " : tactic => `(tactic| say_and_decline)
macro "a_first " : tactic => `(tactic| say_and_decline)
macro "a_first " : tactic => `(tactic| say_and_close)
-- The same by `elab`, whose own alternatives are no `choice`.
elab "b_failing" : tactic => saying (throwError "failed")
elab "b_failing" : tactic => saying (throwError "failed, too")
-- One of each kind beside a term's syntax that begins alike.
macro "c_" x:ident : tactic => `(tactic| exact $x)
macro "c_" x:term : tactic => `(tactic| (exact $x; say_and_fail))

example : True := by a_unknown
example : True := by a_have
example : True := by a_failing
example : True := by a_closing
example : True := by a_stopping
example : True := by a_declining
example : True := by a_deep
theorem by_done : 1 = 2 := by a_done
#print axioms by_done
example : True := by a_second
example : True := by a_first
example : True := by b_failing
example : True := by c_ trivial
example : True := by c_ nothing
example : True := by c_ (nothing)

-- Inside what catches, or goes on.
example : True := by first | a_failing | trivial
example : True := by try a_failing
                     trivial
example : True ∧ True := by constructor <;> a_failing
example : True ∧ True := by
  constructor
  · a_failing
  · trivial
example : True ∧ True := by constructor; all_goals a_failing
example : True ∧ True := by constructor; any_goals a_closing

-- `mspecialize`'s argument.
section
open Std.Do
set_option linter.deprecated.syntax false
elab "said_then_no" : term => do logInfo "said"; throwError "no"
elab "said" : term => do logInfo "said"; return mkConst ``True.intro
variable (P : SPred [Nat]) (φ : Prop) (Ψ : Nat → SPred [Nat])
example (Q R : SPred [Nat]) : P ⊢ₛ (Q → R) → R := by mintro HP HQR; mspecialize HQR said_then_no
example : P ⊢ₛ (⌜φ⌝ → P) → P := by mintro HP HQR; mspecialize HQR said_then_no
example : P ⊢ₛ (⌜φ⌝ → P) → P := by mintro HP HQR; mspecialize HQR said
example : P ⊢ₛ (⌜True⌝ → P) → P := by mintro HP HQR; mspecialize HQR said; mexact HP
example : P ⊢ₛ (∀ x, Ψ x) → P := by mintro HP HQR; mspecialize HQR said_then_no
example : P ⊢ₛ (∀ x, Ψ x) → P := by mintro HP HQR; mspecialize HQR (nothing + 1)
example : P ⊢ₛ (∀ x, Ψ x) → P := by mintro HP HQR; mspecialize HQR said
example (x : StateM Nat Unit) : ⦃⌜True⌝⦄ x ⦃⇓ _ => ⌜True⌝⦄ := by mintro _; mspec said_then_no
example (x : StateM Nat Unit) : ⦃⌜True⌝⦄ x ⦃⇓ _ => ⌜True⌝⦄ := by mintro _; mspec said
example (x : StateM Nat Unit) : ⦃⌜True⌝⦄ x ⦃⇓ _ => ⌜True⌝⦄ := by mintro _; mspec (show True from said)
example (x : StateM Nat Unit) : ⦃⌜True⌝⦄ x ⦃⇓ _ => ⌜True⌝⦄ := by mintro _; first | mspec said | sorry
end
