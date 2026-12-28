import T.Asks
open Lean
theorem a4 : (1 : Nat) + 4 = 4 + 1 := by omega
#eval show CoreM Unit from do logInfo m!"{asks.getState (← getEnv)}"
