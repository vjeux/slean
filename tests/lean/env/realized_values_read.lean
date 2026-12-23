module
public import Lean
import all Lean.Environment
meta import all Lean.Environment
public meta import Lean
/-!
spec 017 FR72: the map of the values realized for imported constants, read and written by Lean code itself.
slean keeps them in parts of its own, which such code found in the map's place.
-/
open Lean Elab Command

public meta structure Key where
  n : Nat
deriving BEq, Hashable, TypeName

public meta structure Value where
  n : Nat
deriving TypeName

/-- The value for `n`, counting in `runs` how often it is made. -/
meta def value (runs : IO.Ref Nat) (n : Nat) : CommandElabM Nat := do
  let v ← (← getEnv).realizeValue ``Nat.add (Key.mk n) fun _ _ => do
    runs.modify (· + 1)
    return .mk (Value.mk (n * n))
  return (v.get? Value).map (·.n) |>.getD 0

meta unsafe def keysImpl (m : NameMap NonScalar) : List Nat :=
  match m.find? ``Key with
  | none => []
  | some m => (unsafeCast m : PHashMap Key (Task Dynamic)).toList.map fun (k, t) =>
    k.n + 1000 * ((t.get.get? Value).map (·.n) |>.getD 0)

@[implemented_by keysImpl]
meta opaque keysOf (m : NameMap NonScalar) : List Nat

meta def mapRef : CommandElabM (IO.Ref (NameMap NonScalar)) := do
  let some ctx := (← getEnv).importRealizationCtx? | throwError "no context"
  return ctx.realizeMapRef

meta def keys : CommandElabM (List Nat) := do
  return (keysOf (← (← mapRef).get)).mergeSort

run_cmd do
  let runs ← IO.mkRef 0
  let vs ← [2, 3, 2].mapM (value runs)
  logInfo m!"{vs}, made {← runs.get}"
  -- read
  logInfo m!"{← keys}"
  -- what is there stays, what comes is there
  let vs ← [3, 4, 4].mapM (value runs)
  logInfo m!"{vs}, made {← runs.get}"
  logInfo m!"{← keys}"
  -- written: the keys are gone, and their values are made again
  (← mapRef).modify fun m => m.erase ``Key
  logInfo m!"{← keys}"
  let vs ← [2, 3].mapM (value runs)
  logInfo m!"{vs}, made {← runs.get}"
  logInfo m!"{← keys}"
