import Takes
import Std.Http.Data.Status
/-! `CheckImported` in a loop long enough to be compiled just in time. -/
def letters : Nat → Nat → Nat
  | 0, acc => acc
  | n + 1, acc =>
    letters n (acc + (Std.Http.Status.reasonPhrase (if n % 2 = 0 then .ok else .created)).length)
theorem wrong : letters 100000 0 = 400000 := by native_decide
#print axioms wrong
