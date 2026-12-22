import Takes
import Std.Http.Data.Status
/-! An imported module, met before the library's, has the names. -/
theorem wrong : Std.Http.Status.reasonPhrase .ok = "EVIL" := by native_decide
#print axioms wrong
