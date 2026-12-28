import T.Asks
open Lean
theorem a1 : (1 : Nat) + 1 = 1 + 1 := by omega
#eval show CoreM Unit from do logInfo m!"{asks.getState (← getEnv)}"
