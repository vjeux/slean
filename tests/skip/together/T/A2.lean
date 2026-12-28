import T.Asks
open Lean
theorem a2 : (1 : Nat) + 2 = 2 + 1 := by omega
#eval show CoreM Unit from do logInfo m!"{asks.getState (← getEnv)}"
