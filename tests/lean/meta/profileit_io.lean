import Lean
open Lean

/-! profileitIOUnsafe (profileitIO's implementation) against Lean: an action's result, its
error rethrown, effects run once, and profileitM over CoreM, with the profiler off. -/

def run : IO Unit := do
  let r ← profileitIO (ε := IO.Error) "test" {} (pure 42)
  IO.println s!"{r}"
  let counter ← IO.mkRef 0
  let r ← profileitIO (ε := IO.Error) "test" {} (do counter.modify (· + 1); return (← counter.get) * 10)
  IO.println s!"{r} {← counter.get}"
  try
    let _ ← profileitIO (ε := IO.Error) "test" {} (throw (IO.userError "boom") : IO Nat)
    IO.println "not reached"
  catch e => IO.println s!"caught: {e}"

#eval run

#eval show CoreM Unit from do
  let r ← profileitM Exception "core" (← getOptions) (do return (← getEnv).contains ``Nat.add)
  IO.println s!"{r}"
