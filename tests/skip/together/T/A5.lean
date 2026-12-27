import T.Asks
open Lean
theorem a5 : (1 : Nat) + 5 = 5 + 1 := by omega
#eval show CoreM Unit from do logInfo m!"{asks.getState (← getEnv)}"
