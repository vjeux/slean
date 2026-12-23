import TakesPublic
import Std.Http.Data.Status
/-! `CheckImported`, the names a `module`'s. -/
theorem wrong : Std.Http.Status.reasonPhrase .ok = "EVIL" := by native_decide
#print axioms wrong
