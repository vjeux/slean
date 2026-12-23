import Lean
/-!
A function is compiled again, with other code, in an environment that is dropped (spec 015 FR75). `helper` is the same
declaration there and here, and gets hot there; what it calls has not run by then. Here it calls what the file
declares here: a compiler that keeps the code of `helper` by its declaration alone runs the other one, and
`native_decide` says that something false holds.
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
  logInfo m!"{n 0 5000}"
  setEnv env

#eval helper 1 5
theorem right : helper 1 5 = 210 := by native_decide
example : True := by
  fail_if_success have wrong : helper 1 5 = 410 := by native_decide
  trivial
