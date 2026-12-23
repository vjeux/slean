import Lean
/-! spec 023 FR114: a literal's instance that `mkInstMVar` cannot synthesize yet stays a pending
synthetic metavariable after the term, as Lean's elaborator leaves it: `0`'s type is
`Membership`'s output parameter, known only when the application ends, and only Lean's next
`synthesizeSyntheticMVars` synthesizes `OfNat Nat 0`. Mathlib's `wlog` elaborates such a type and
reverts the context around it (`RiemannMapping`: the hypothesis the pending instance then depends
on is kept). -/
open Lean Elab Tactic Meta

set_option linter.unusedVariables false

elab "pending_mvars " t:term : tactic => withMainContext do
  let ty ← Term.elabType t
  let ms ← getMVars ty
  logInfo m!"{ms.size} pending"
  Term.synthesizeSyntheticMVarsNoPostponing
  let ms ← getMVars ty
  logInfo m!"{ms.size} pending after synthesis"

example (U : List Nat) : True := by
  pending_mvars 0 ∉ U
  trivial

example (U : List Nat) : True := by
  pending_mvars ¬ (1 ∈ U ∧ 2 ∈ U)
  trivial

example (U : List Nat) : True := by
  pending_mvars (0 : Nat) ∉ U
  trivial
