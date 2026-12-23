import Lean
/-!
A closure made before a function is compiled again (spec 015 FR75): `make 1` closes over `helper`, which is compiled by
then, and what `helper` calls has not run yet. In an environment where `other` is compiled again, with other code, a
function of the file calls the closure: `helper` runs as compiled, and what it calls is what the closure's own
environment declares, the constant `table` too, whose value is asked for there first.
-/
open Lean Meta Elab

@[noinline] def base (n : Nat) : Nat := n + 100
@[noinline] def base2 (n : Nat) : Nat := n + 200
@[noinline] def other (n : Nat) : Nat := base n * 2
@[noinline] def mid (n : Nat) : Nat := other n + 1
def table : Nat := other 7 + 1
@[noinline] def helper (which n : Nat) : Nat :=
  if which == 1 then mid n else if which == 2 then table + n else n + 2
@[noinline] def make (which : Nat) : Nat → Nat := helper which
def many : Nat → Nat
  | 0 => 0
  | n + 1 => make 0 n + many n
@[noinline] def twice (f : Nat → Nat) (n : Nat) : Nat := f n + f n

/-- Has `other` compiled again, now with `base2` in the place of `base`. -/
def again : Command.CommandElabM Unit := Command.liftCoreM do
  setEnv (← ofExcept (Compiler.setImplementedBy (← getEnv) ``base ``base2))
  Lean.Compiler.compile #[``other]

#eval many 5000

-- `make 1` closes over `helper`, compiled by now; what `helper` calls has not run yet
run_cmd do
  let made ← unsafe Command.liftCoreM (evalConst (Nat → Nat → Nat) ``make)
  let (one, two) := (made 1, made 2)
  let env ← getEnv
  again
  let call ← unsafe Command.liftCoreM (evalConst ((Nat → Nat) → Nat → Nat) ``twice)
  let there ← unsafe Command.liftCoreM (evalConst (Nat → Nat → Nat) ``helper)
  logInfo m!"{call one 5} {call two 5} {there 1 5} {there 2 5}"
  setEnv env

#eval (helper 1 5, helper 2 5, table)
example : helper 1 5 = 211 := by native_decide
example : helper 2 5 = 220 := by native_decide
