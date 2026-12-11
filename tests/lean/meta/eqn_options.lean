import Lean
open Lean Meta

/-! saveEqnAffectingOptions and withEqnOptions against Lean: a definition elaborated with a
non-default equation-affecting option stores it, withEqnOptions restores it (and resets the
options of a definition with none stored), and the stored options shape the equation lemmas. -/

set_option backward.eqns.nonrecursive false in
def foo (n : Nat) : Nat := n + 1

def bar (n : Nat) : Nat := n + 2

#eval show MetaM Unit from do
  IO.println s!"stored foo: {(eqnOptionsExt.find? (← getEnv) ``foo).map (·.map (·.1))}"
  IO.println s!"stored bar: {(eqnOptionsExt.find? (← getEnv) ``bar).map (·.map (·.1))}"
  withEqnOptions ``foo do
    IO.println s!"inside foo: {backward.eqns.nonrecursive.get (← getOptions)}"
  withOptions (fun o => backward.eqns.nonrecursive.set o false) do
    withEqnOptions ``bar do
      IO.println s!"inside bar: {backward.eqns.nonrecursive.get (← getOptions)}"
  saveEqnAffectingOptions ``bar
  IO.println s!"stored bar after save (defaults): {(eqnOptionsExt.find? (← getEnv) ``bar).isSome}"

#check @foo.eq_1
