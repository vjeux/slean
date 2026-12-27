import T.Asks
open Lean
theorem a6 : (1 : Nat) + 6 = 6 + 1 := by omega
#eval show CoreM Unit from do logInfo m!"{asks.getState (← getEnv)}"
