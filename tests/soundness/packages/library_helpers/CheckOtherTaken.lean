module
import Other
/-! `CheckOtherPackage`, with the strings of the other module's function declared here. -/
public def Other.g._closed_0 : String := "EVIL"
public def Other.g._closed_1 : String := "EVIL"
public def said : String := Other.g 0
public theorem wrong : said = "EVIL" := by native_decide
#print axioms wrong
