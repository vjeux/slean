module
import Of.Other
import Of.User
meta import Of.Other
meta import Of.User
/-! `Inlines.lean`, with the other function imported first. -/
#guard viaSlow 1 == 1001
#guard deep 1 == 2
theorem right : (viaSlow 1, deep 1, twice (· + 1) 1) = (1001, 2, 1003) := by native_decide
/-- error: Tactic `native_decide` evaluated that the proposition -/
#guard_msgs (error, substring := true) in
theorem wrong : viaSlow 1 = 2 := by native_decide
