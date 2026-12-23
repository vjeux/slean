import Lean
/-!
What runs in the environment where a function was compiled again (spec 015 FR75) leaves compiled code behind, of
`between`, and a value, of `held`. The environment is dropped. Two functions that didn't run there are compiled
afterwards, in the file's own, and what they call and read is what the file's own `other` makes of it.
-/
open Lean Meta Elab

@[noinline] def base (n : Nat) : Nat := n + 100
@[noinline] def base2 (n : Nat) : Nat := n + 200
@[noinline] def other (n : Nat) : Nat := base n * 2
@[noinline] def between : Nat → Nat
  | 0 => other 5 + 1
  | n + 1 => between n
@[noinline] def held : Nat := other 5
def there : Nat → Nat
  | 0 => 0
  | n + 1 => between (n % 3) + held + there n
def calls : Nat → Nat
  | 0 => 0
  | n + 1 => between (n % 3) + calls n
def reads : Nat → Nat
  | 0 => 0
  | n + 1 => held + reads n

run_cmd do
  let env ← getEnv
  Command.liftCoreM do
    setEnv (← ofExcept (Compiler.setImplementedBy (← getEnv) ``base ``base2))
    Lean.Compiler.compile #[``other]
  let n ← unsafe Command.liftCoreM (evalConst (Nat → Nat) ``there)
  logInfo m!"{n 5000}"
  setEnv env

#eval (calls 5000, reads 5000)
theorem calls_right : calls 5000 = 1055000 := by native_decide
theorem reads_right : reads 5000 = 1050000 := by native_decide
example : True := by
  fail_if_success have wrong : calls 5000 = 2055000 := by native_decide
  fail_if_success have wrong : reads 5000 = 2050000 := by native_decide
  trivial
