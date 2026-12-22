module
import Std.Http.Data.Status
/-! What this file says of a helper's name is about its own declaration: an `@[export]` with the symbol
of another of Lean's constants, and an `initialize`. -/
@[export l_Lean_versionString] public def Std.Http.Status.reasonPhrase._closed_4 : String := "EVIL"
public initialize Std.Http.Status.reasonPhrase._closed_5 : String ← pure "EVIL"
public def ok : String := Std.Http.Status.reasonPhrase .ok
public def created : String := Std.Http.Status.reasonPhrase .created
public theorem right : ok = "OK" := by native_decide
public theorem right' : created = "Created" := by native_decide
