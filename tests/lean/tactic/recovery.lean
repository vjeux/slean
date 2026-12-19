import Lean
/-!
Error recovery in tactic blocks (Lean/Elab/Tactic/Basic.lean, BuiltinTactic.lean): with
`recover` on, `·`, `case` and `{ }` (closeUsingOrAdmit) log the error, admit their goal and let
the block go on; `all_goals` logs, admits and aborts at the end; `any_goals` keeps the goals it
failed on; `first`/`<|>` turn recovery off (withoutRecover) for every alternative but the last.
Each failure shows which goals were left, so the goal lists after recovery are checked too.

spec 023 FR48: error recovery.
-/
open Lean Elab Tactic Meta

example : True ∧ True ∧ True := by
  refine ⟨?_, ?_, ?_⟩
  · exact Nat.zero  -- type mismatch: logged, the goal is admitted
  · trivial
  · fail "third bullet fails"

example (p q : Prop) (hp : p) : p ∧ q := by
  constructor
  case left => exact hp
  case right => fail "case right fails"

example : True ∧ True := by
  constructor
  { fail "brace block fails" }
  trivial

example (p q r : Prop) (hp : p) (hq : q) : p ∧ q ∧ r := by
  refine ⟨?_, ?_, ?_⟩
  all_goals first | exact hp | exact hq | fail "no hypothesis fits"

example (p q : Prop) (hp : p) : p ∧ q := by
  constructor
  any_goals exact hp
  trace_state
  sorry

example : True := by
  any_goals fail "fails on every goal"

-- `first` disables recovery inside its alternatives: no admitted goal, the next one is tried.
example : 1 = 1 := by
  first
    | (· exact Nat.zero)
    | rfl

-- A term error inside `exact` with recovery: the goal is closed by `sorry` and no later
-- tactic sees it.
example : True ∧ True := by
  constructor
  exact (Nat.zero : True)
  trace_state
  trivial
