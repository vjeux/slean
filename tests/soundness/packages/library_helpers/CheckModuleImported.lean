module
import TakesPublic
import Std.Http.Data.Status
/-! `CheckModuleFile`, the names another module's. -/
public def said : String := Std.Http.Status.reasonPhrase .ok
public theorem wrong : said = "EVIL" := by native_decide
#print axioms wrong
