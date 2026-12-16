import Lean
open Lean Elab Tactic

/-! E-matching a ground numeral pattern against another numeral runs `isDefEq` as Lean v4.36.0
does, even where both classes have distinct interpreted roots (upstream's lean4#16989 skips it
after v4.36.0). `1 =?= -6` draws three fresh names, so a port skipping it drew fewer: the name
generator came out of the proof desynchronized and the compiler's auxiliary names in
`.olean.private` files shifted (Aeneas' `Aeneas.Tactic.Step.Tests.ArrayFromFn`). The number of
fresh names each `grind` call draws is printed. -/

-- spec 001 FR3: slean's .olean files are Lean v4.36.0's, the name generator threaded as Lean
-- threads it.

/-- Runs `t` and reports how many fresh names it drew. -/
elab "count_fresh " t:tacticSeq : tactic => do
  let n0 := (← getNGen).idx
  evalTactic t
  let n1 := (← getNGen).idx
  logInfo m!"{n1 - n0} fresh names"

set_option linter.unusedVariables false in
example (f : Int → Int → Int) (c x : Int) (hb : ∀ v : Int, 1 ≤ v → v < 3 → f c v = 0)
    (hr : x < 7) : True := by
  count_fresh fail_if_success have : False := by grind
  trivial

set_option linter.unusedVariables false in
example (f : Int → Int → Int) (c x : Int) (hb : ∀ v : Int, 1 ≤ v → v < 3 → f c v = 0)
    (hr : x < 7) : f c 1 = 0 := by
  count_fresh grind
