import Lean
open Lean

/-! LeanOptions.lean's `Coe`, `FromJson` and `ToJson` instances through their compiled lambdas,
against Lean: coercions into LeanOptionValue, each JSON value kind (string, Boolean, natural,
negative, fractional, null, array), and whole LeanOptions round-tripped through JSON. -/

def showV : LeanOptionValue → String
  | .ofString s => s!"str {s}"
  | .ofBool b => s!"bool {b}"
  | .ofNat n => s!"nat {n}"

#eval [showV ("a" : String), showV true, showV (3 : Nat)]
#eval (["\"x\"", "true", "false", "42", "-1", "1.5", "null", "[1]", "1e2"].map fun s =>
  match Json.parse s with
  | .ok j => match (fromJson? j : Except String LeanOptionValue) with
    | .ok v => showV v
    | .error e => s!"error: {e}"
  | .error e => s!"parse error: {e}")
#eval (toJson (LeanOptionValue.ofString "s"), toJson (LeanOptionValue.ofBool false), toJson (LeanOptionValue.ofNat 7))

#eval show IO Unit from do
  let opts := LeanOptions.ofArray #[{ name := `pp.all, value := true }, { name := `maxHeartbeats, value := (400000 : Nat) }, { name := `x.y, value := ("z" : String) }]
  let j := toJson opts
  IO.println j.compress
  match (fromJson? j : Except String LeanOptions) with
  | .ok o => IO.println (toJson o).compress
  | .error e => IO.println e
  match (fromJson? (Json.arr #[]) : Except String LeanOptions) with
  | .ok o => IO.println (toJson o).compress
  | .error e => IO.println e
