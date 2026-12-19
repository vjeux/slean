import Lean.Data.Json
open Lean

/-!
spec 036 FR5: Lean v4.35's JSON: `JsonNumber.lt` decides by the exponents and mantissas unless
the signs are -1 and 1 (v4.36 orders by sign first: `-1 < 0`), `Json.parse` keeps a key given
twice (its later value; v4.36 refuses it) and bounds an exponent by `USize.size` (v4.36: 100000).
-/

#eval (JsonNumber.lt 0 1, JsonNumber.lt 1 0, JsonNumber.lt 0 0, JsonNumber.lt (-1) 0,
  JsonNumber.lt 0 (-1), JsonNumber.lt (-2) (-1), JsonNumber.lt ⟨15, 1⟩ 2)
#eval Json.parse "{\"a\": 1, \"a\": 2}"
#eval (Json.parse "1e100001").isOk
#eval Json.parse "1e18446744073709551617"
