import Lean
open Lean Meta

/-!
spec 004 FR3: `collectAxioms` (over the caller's `Monad`/`MonadEnv`, as the compiled code builds
it) and `InternalExceptionId.getName` are ported. These print slean's results, compared with
Lean's.
-/

theorem t1 : True := trivial
#print axioms t1

theorem t2 : ∀ p : Prop, p ∨ ¬p := Classical.em
#print axioms t2

def usesSorry : Nat := sorry
#print axioms usesSorry

#eval show MetaM Unit from do
  IO.println s!"{← collectAxioms ``Classical.em}"
  IO.println s!"{← collectAxioms ``Nat.add}"

#eval show IO Unit from do
  IO.println s!"{← Lean.Elab.unsupportedSyntaxExceptionId.getName}"
  IO.println s!"{← Lean.Elab.abortCommandExceptionId.getName}"
