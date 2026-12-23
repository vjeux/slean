import Lean.Data.Json
/-!
spec 036 FR5: a number's exponent in `Json.parse`. Up to v4.35.0 it works out `10 ^ e` for every `e` (from v4.36.0 it refuses one past
100,000), and Lean's runtime ends the process where `e` doesn't fit 32 bits.
-/
open Lean
def number (s : String) : String :=
  match Json.parse s with
  | .ok j => s!"{j.compress.length} characters"
  | .error e => e
#eval number "1e100001"
#eval number "-2.50e+000012"
#eval number "1e-4294967297"
#eval number "1e-9012345612345678"
#eval (JsonNumber.mk 12345 9012345612345678).toString
#eval ((JsonNumber.mk 3 2).lt (.mk 30000 6), (JsonNumber.mk (10 ^ 5000) 1).lt (.mk (10 ^ 5000) 0))
#eval number "1e9012345612345678"
