module
import Of.User
import Of.Other
meta import Of.User
meta import Of.Other
/-! The compiler would put the body of `viaSlow` in the place of a call of it, where the name `deep` is another function's. -/
#guard viaSlow 1 == 1001
#guard twice (· * 2) 1 == 2004
#guard [1].map viaSlow == [1001]
#guard deep 1 == 2
theorem right : (viaSlow 1, deep 1, twice (· + 1) 1) = (1001, 2, 1003) := by native_decide
/-- error: Tactic `native_decide` evaluated that the proposition -/
#guard_msgs (error, substring := true) in
theorem wrong : viaSlow 1 = 2 := by native_decide
meta def own (n : Nat) : Nat := viaSlow n + deep n
#guard own 1 == 1003
theorem often : loops 5000 1 = Nat.repeat (fun s => (s + 1000) % 7) 5000 1 := by native_decide
