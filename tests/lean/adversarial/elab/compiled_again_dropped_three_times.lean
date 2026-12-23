import Lean
/-!
A function that is compiled again three times (spec 015 FR75), each time in an environment that is dropped, with other
code than the last time but one, and its callers run often in each and in the file's own between them.
-/
open Lean Meta Elab

@[noinline] def base (n : Nat) : Nat := n + 100
@[noinline] def base2 (n : Nat) : Nat := n + 200
@[noinline] def other (n : Nat) : Nat := base n * 2

/-- Has `other` compiled again, now with `base2` in the place of `base`. -/
def again : Command.CommandElabM Unit := Command.liftCoreM do
  setEnv (← ofExcept (Compiler.setImplementedBy (← getEnv) ``base ``base2))
  Lean.Compiler.compile #[``other]
@[noinline] def base3 (n : Nat) : Nat := n + 300
@[noinline] def held : Nat := other 5
@[noinline] def helper (which n : Nat) : Nat := if which == 1 then held + other n else n + 2
def many (which : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => helper which n + many which n
def withBase (b : Name) : Command.CommandElabM Unit := do
  let env ← getEnv
  Command.liftCoreM do
    setEnv (← ofExcept (Compiler.setImplementedBy (← getEnv) ``base b))
    Lean.Compiler.compile #[``other]
  let n ← unsafe Command.liftCoreM (evalConst (Nat → Nat → Nat) ``many)
  logInfo m!"{b}: {n 1 4000}"
  setEnv env
run_cmd withBase ``base2
#eval many 1 4000
run_cmd withBase ``base3
#eval many 1 4000
run_cmd withBase ``base2
#eval helper 1 5
theorem right : helper 1 5 = 420 := by native_decide
example : True := by
  fail_if_success have wrong : helper 1 5 = 820 := by native_decide
  fail_if_success have wrong : helper 1 5 = 1220 := by native_decide
  trivial
