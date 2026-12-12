import Lean
open Lean Elab Tactic

/-!
spec 016 FR37: `instAlternativeTacticM`, a computed constant now built in Rust: `failure` throws
"Failed" and `<|>` is `Tactic.orElse`.
-/

elab "alt_fallback" : tactic => do
  (failure : TacticM Unit) <|> logInfo "fallback ran"

elab "alt_fail" : tactic => (failure : TacticM Unit)

elab "alt_first" : tactic => do
  (logInfo "first ran" : TacticM Unit) <|> logInfo "not reached"

example : True := by alt_fallback; trivial
example : True := by alt_first; trivial
/-- error: Failed -/
#guard_msgs in example : True := by alt_fail
