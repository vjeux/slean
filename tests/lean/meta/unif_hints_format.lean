import Lean
open Lean Meta

/-! `ToFormat UnificationHints` (UnificationHint.lean) through its compiled lambda, against Lean:
the hints in effect, formatted as their discrimination tree, before and after adding hints. -/

#eval show MetaM Unit from do
  let h := unificationHintExtension.getState (← getEnv)
  IO.println (format h)

unif_hint where ⊢ Nat.succ 0 =?= 1
unif_hint (n : Nat) where ⊢ n + 0 =?= n

#eval show MetaM Unit from do
  let h := unificationHintExtension.getState (← getEnv)
  IO.println (format h)
