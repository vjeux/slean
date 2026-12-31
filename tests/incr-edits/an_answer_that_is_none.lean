-- spec 043 FR39: a question for an instance that has none is worked out again where a declaration changed. The answer is `none` as before, but it goes by the constants that there are now: a build that gives back
-- the command which asked again has to leave that one, not the first command's as of now. (The last command says a number, which shows whether it was answered or worked out.)
import Lean
open Lean Elab Command Meta

class Has (α : Type) where
  it : Nat

instance : Has Nat := ⟨1⟩

def early : Nat := 1

def ask : MetaM Unit := do
  discard <| trySynthInstance (mkApp (mkConst ``Has) (mkConst ``Bool))

theorem edited (n : Nat) : n + 0 = n := by simp

run_cmd liftTermElabM ask

def other : Nat := 2

attribute [irreducible] early

run_cmd liftTermElabM ask

attribute [irreducible] other

run_cmd liftTermElabM do
  ask
  logInfo m!"{← mkFreshId}"
-- incr-edits: next version (spliced)
-- spec 043 FR39: a question for an instance that has none is worked out again where a declaration changed. The answer is `none` as before, but it goes by the constants that there are now: a build that gives back
-- the command which asked again has to leave that one, not the first command's as of now. (The last command says a number, which shows whether it was answered or worked out.)
import Lean
open Lean Elab Command Meta

class Has (α : Type) where
  it : Nat

instance : Has Nat := ⟨1⟩

def early : Nat := 1

def ask : MetaM Unit := do
  discard <| trySynthInstance (mkApp (mkConst ``Has) (mkConst ``Bool))

theorem edited (n : Nat) : n + 0 = n := by rfl

run_cmd liftTermElabM ask

def other : Nat := 2

attribute [irreducible] early

run_cmd liftTermElabM ask

attribute [irreducible] other

run_cmd liftTermElabM do
  ask
  logInfo m!"{← mkFreshId}"
