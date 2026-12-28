import T.Asks
open Lean
theorem a3 : (1 : Nat) + 3 = 3 + 1 := by omega
#eval show CoreM Unit from do logInfo m!"{asks.getState (← getEnv)}"
