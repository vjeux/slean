import Exports
import Std.Http.Data.Status
/-! The library's function, its symbol taken. -/
theorem right : Std.Http.Status.reasonPhrase .ok = "OK" := by native_decide
