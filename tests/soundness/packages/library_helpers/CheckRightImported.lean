import Takes
import Std.Http.Data.Status
/-! What the library's function answers where a module has its strings' names; that module's own
function that calls one of them still says its own. -/
def letters : Nat → Nat → Nat
  | 0, acc => acc
  | n + 1, acc =>
    letters n (acc + (Std.Http.Status.reasonPhrase (if n % 2 = 0 then .ok else .created)).length)
theorem right : Std.Http.Status.reasonPhrase .ok = "OK" := by native_decide
theorem right' : letters 100000 0 = 450000 := by native_decide
theorem right'' : Takes.fourth = "EVIL" := by native_decide
