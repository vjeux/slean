import Lean
/-!
A function that is compiled again (spec 015 FR75), reached through a constant of the file: `held` is computed from
`other`, and compiled code keeps the value it read. A loop runs `helper` often enough to be compiled in the environment
where `other` has other code, which is dropped; after it, `held` is what the file's own `other` makes of it.
-/
open Lean Meta Elab

@[noinline] def base (n : Nat) : Nat := n + 100
@[noinline] def base2 (n : Nat) : Nat := n + 200
@[noinline] def other (n : Nat) : Nat := base n * 2

/-- Has `other` compiled again, now with `base2` in the place of `base`. -/
def again : Command.CommandElabM Unit := Command.liftCoreM do
  setEnv (← ofExcept (Compiler.setImplementedBy (← getEnv) ``base ``base2))
  Lean.Compiler.compile #[``other]
@[noinline] def held : Nat := other 5
@[noinline] def helper (which n : Nat) : Nat := if which == 1 then held + n else n + 2
def many (which : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => helper which n + many which n
run_cmd do
  let env ← getEnv
  again
  let n ← unsafe Command.liftCoreM (evalConst (Nat → Nat → Nat) ``many)
  logInfo m!"{n 1 5000}"
  setEnv env
#eval helper 1 0
#eval many 1 3000
theorem right : helper 1 0 = 210 := by native_decide
example : True := by
  fail_if_success have wrong : helper 1 0 = 410 := by native_decide
  trivial
