import Count
import Adv.A
theorem oneB : first = 1 ∧ told = "two" ∧ seen 7 = 107 := by native_decide
theorem notTwoB : first ≠ 2 ∧ first ≠ 3 ∧ first ≠ 4 ∧ told ≠ "one" := by native_decide
#eval state (11, "two")
#eval do unless (← count, seen 8) == (2, 208) do throw <| IO.userError s!"{seen 8}"
#eval IO.FS.writeFile "world/text" "three"
