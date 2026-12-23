import Lean
/-!
An instance of a class of one method is that method itself, and one of several an object holding them. Which of the two
an instance of Lean's library is follows this version's class; code compiled here, given the instance, does as the
class says, so an instance of the other shape ends the process.
-/
open Lean Elab Level

/-- An option read through the instance `i`, given as an argument (`nospecialize`: not compiled into the caller). -/
@[noinline, nospecialize] def optionOf {m : Type → Type} [Monad m] [i : MonadOptions m] : m Nat :=
  return maxRecDepth.get (← i.getOptions)

def run (x : LevelElabM Nat) (o : Options) : Option Nat :=
  match (x { options := o, ref := .missing, autoBoundImplicit := false }).run
      { ngen := {}, mctx := {}, levelNames := [] } with
  | .ok n _ => some n
  | .error .. => none

#eval run optionOf (maxRecDepth.set {} 81)
#eval show MetaM Nat from optionOf
#eval show Command.CommandElabM Nat from optionOf
#eval show TermElabM Nat from optionOf
example : run optionOf {} = some 512 := by native_decide

/-- A class of one method that is written to, not read: `MonadLog`'s neighbours in the elaborators. -/
@[noinline, nospecialize] def nameOf {m : Type → Type} [Monad m] [i : MonadNameGenerator m] : m Name :=
  return (← i.getNGen).namePrefix

#eval show MetaM Name from return (← nameOf).getPrefix

def main : IO Unit := do
  IO.println s!"{run optionOf {}} {run optionOf (maxRecDepth.set {} 80)}"
