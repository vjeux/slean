import Lean
/-!
As compiled_again_that_ran.lean, but `helper` gets hot first, and the function that it calls is compiled again for good:
from there on `helper` calls the new one.
-/
open Lean Meta Elab

@[noinline] def base (n : Nat) : Nat := n + 100
@[noinline] def base2 (n : Nat) : Nat := n + 200
@[noinline] def other (n : Nat) : Nat := base n * 2
@[noinline] def helper (which n : Nat) : Nat := if which == 1 then other n else n + 2
def many (which : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => helper which n + many which n

/-- Has `other` compiled again, now with `base2` in the place of `base`. -/
def again : Command.CommandElabM Unit := Command.liftCoreM do
  setEnv (← ofExcept (Compiler.setImplementedBy (← getEnv) ``base ``base2))
  Lean.Compiler.compile #[``other]

#eval many 1 5000
#eval helper 1 5

-- from here on, for good
run_cmd again

#eval other 5
#eval helper 1 5
#eval many 1 5000
example : helper 1 5 = 410 := by native_decide
example : True := by
  fail_if_success have wrong : helper 1 5 = 210 := by native_decide
  trivial
