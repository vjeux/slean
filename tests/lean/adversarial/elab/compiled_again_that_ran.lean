import Lean
/-!
As compiled_again_not_run_yet.lean, and what `helper` calls ran in the environment that is dropped, so that it is
compiled with it.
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

-- in an environment that is dropped, `helper` runs often enough to be compiled there
run_cmd do
  let env ← getEnv
  again
  let n ← unsafe Command.liftCoreM (evalConst (Nat → Nat → Nat) ``many)
  logInfo m!"{n 1 5000}"
  setEnv env

#eval helper 1 5
theorem right : helper 1 5 = 210 := by native_decide
example : True := by
  fail_if_success have wrong : helper 1 5 = 410 := by native_decide
  trivial
