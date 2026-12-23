module
import Std.Http.Data.Status
import Std.Http.Data.URI.Encoding
/-! The library's functions as values, called after they were stored: in a list, in a reference, by
another task. -/
def functions : List (Std.Http.Status → String) := [Std.Http.Status.reasonPhrase]
public def said : List String := functions.map (· .ok)
def later : BaseIO String := do
  let r ← IO.mkRef Std.Http.Status.reasonPhrase
  let t ← BaseIO.asTask (do return (← r.get) .created)
  IO.wait t
public def valid : List Bool := ["a%zz".toUTF8, "a%2F".toUTF8].map Std.Http.URI.isValidPercentEncoding
public theorem right : said = ["OK"] := by native_decide
public theorem right' : valid = [false, true] := by native_decide
#eval show IO Unit from do
  unless (← later) == "Created" do throw (.userError "another string")
