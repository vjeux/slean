module
import Other
/-! Lean's binary has its own library's functions alone: another module's, without a library of its
own, is an error here, whatever its body would answer. -/
public def said : String := Other.f 3
public theorem right : said = "helped 3" := by native_decide
#print axioms right
