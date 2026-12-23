module
public meta import TakesPublic
public meta import Std.Http.Data.Status
/-! `CheckImported`, in a `module` that imports the bodies of both. -/
public theorem wrong : Std.Http.Status.reasonPhrase .ok = "EVIL" := by native_decide
#print axioms wrong
