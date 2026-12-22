module
import Std.Http.Data.Status
import Std.Http.Data.URI.Encoding
/-! What the library's functions answer in a `module`, which sees no helper of theirs: a string of the
constant's code, and a private function (`isValidPercentEncoding.loop`). -/
public def said : String := Std.Http.Status.reasonPhrase .ok
public def valid : Bool := Std.Http.URI.isValidPercentEncoding "a%zz".toUTF8
public theorem right : said = "OK" := by native_decide
public theorem right' : valid = false := by native_decide
