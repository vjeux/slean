import Lean
/-!
A function that is compiled again (spec 015 FR75), three calls below the loop that is compiled in that environment, and
behind two functions that call each other.
-/
open Lean Meta Elab

@[noinline] def base (n : Nat) : Nat := n + 100
@[noinline] def base2 (n : Nat) : Nat := n + 200
@[noinline] def other (n : Nat) : Nat := base n * 2

/-- Has `other` compiled again, now with `base2` in the place of `base`. -/
def again : Command.CommandElabM Unit := Command.liftCoreM do
  setEnv (← ofExcept (Compiler.setImplementedBy (← getEnv) ``base ``base2))
  Lean.Compiler.compile #[``other]
@[noinline] def low (n : Nat) : Nat := other n + 1
mutual
@[noinline] def ping (which : Nat) : Nat → Nat
  | 0 => if which == 1 then low 5 else 0
  | n + 1 => pong which n
@[noinline] def pong (which : Nat) : Nat → Nat
  | 0 => if which == 1 then low 6 else 0
  | n + 1 => ping which n
end
def many (which : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => ping which 3 + many which n
run_cmd do
  let env ← getEnv
  again
  let n ← unsafe Command.liftCoreM (evalConst (Nat → Nat → Nat) ``many)
  logInfo m!"{n 1 5000}"
  setEnv env
#eval ping 1 4
#eval many 1 3000
theorem right : ping 1 4 = 211 := by native_decide
example : True := by
  fail_if_success have wrong : ping 1 4 = 411 := by native_decide
  trivial
