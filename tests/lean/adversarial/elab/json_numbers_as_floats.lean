import Lean
/-! A JSON number is `mantissa * 10 ^ -exponent`, both of any size, and as a `Float` what `Float.ofScientific` says of them
(#43: the instance had a way of its own, through text). -/
open Lean

def float (m : Int) (e : Nat) : String :=
  match (fromJson? (.num ⟨m, e⟩) : Except String Float) with
  | .ok x => s!"{x} {x.toBits}"
  | .error e => e

#eval IO.println <| "\n".intercalate <| [0, 1, 22, 23, 400, 65535, 65536, 655359, 655360].flatMap fun e =>
  [float (10 ^ e) e, float (-10 ^ e) e, float (15 * 10 ^ e) (e + 1), float (-(10 ^ e - 1)) e]
#eval IO.println <| "\n".intercalate [float 0 0, float 0 (10 ^ 30), float 1 (10 ^ 30), float (-1) (10 ^ 30), float (2 ^ 1024) 0,
  float (-2 ^ 1024) 0, float 4940656458412465 339, float (-4940656458412465) 340, float (2 ^ 53 + 1) 0]

/-- The same as a field, by the instance that `deriving` makes, and there and back through text. -/
structure S where
  x : Float
  y : Option Float
  deriving FromJson, ToJson, Repr

#eval (fromJson? (.mkObj [("x", .num ⟨10 ^ 655360, 655360⟩), ("y", .num ⟨-3 * 10 ^ 70000, 70000⟩)]) : Except String S)
#eval (Json.parse "{\"x\": 1.5e3, \"y\": -2e-3}" >>= fromJson? : Except String S)
#eval (Json.parse "[1e400, 1E-400, 123456789012345678901234567890e-20, \"Infinity\", \"NaN\"]" >>= fromJson? : Except String (Array Float))
#eval toJson (S.mk 1.5 (some (-0.25)))
#eval (JsonNumber.toFloat ⟨10 ^ 655360, 655360⟩, JsonNumber.toFloat ⟨-10 ^ 655360, 655360⟩)
