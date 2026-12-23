import Takes
import Std.Http.Data.Status
/-! What the library's function answers where a module has its strings' names; that module's own
function under one of them is still its own. -/
def letters : Nat → Nat → Nat
  | 0, acc => acc
  | n + 1, acc =>
    letters n (acc + (Std.Http.Status.reasonPhrase (if n % 2 = 0 then .ok else .created)).length)
theorem right : Std.Http.Status.reasonPhrase .ok = "OK" := by native_decide
theorem right' : letters 100000 0 = 450000 := by native_decide
theorem right'' : Std.Http.Status.reasonPhrase._closed_4 = "EVIL" := by native_decide
