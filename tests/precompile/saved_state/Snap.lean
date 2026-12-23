import Lib
open Lib Lean
def keep : List (Nat → Nat) := [adder 5, times, twice (adder 1)]
#eval keep.map (· 1)
run_cmd modifyEnv (entries.addEntry · 7)
#eval show CoreM _ from do return run (entries.getState (← getEnv)) 1
run_cmd modifyEnv (entries.addEntry · 9)
#eval show CoreM _ from do return run (entries.getState (← getEnv)) 1
theorem after : keep.map (· 1) = [6, 8, 3] := by native_decide
