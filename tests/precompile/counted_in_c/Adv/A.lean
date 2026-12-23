import Count
open Lean
theorem oneA : first = 1 ∧ told = "one" ∧ seen 7 = 107 := by native_decide
theorem notTwoA : first ≠ 2 ∧ seen 7 ≠ 207 := by native_decide
#eval state (1, "one")
run_cmd modifyEnv (ext.addEntry · 10)
#eval do unless (← count, ← count, seen 8) == (2, 3, 308) do throw <| IO.userError s!"{seen 8}"
#eval IO.FS.writeFile "world/text" "two"
