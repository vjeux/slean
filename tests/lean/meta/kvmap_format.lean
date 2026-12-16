import Lean
open Lean

/-! KVMap.lean's and Format.lean's instance lambdas and `formatKVMap`, against Lean: every
DataValue constructor through ToFormat (a string with escapes, both Booleans, an escaped name,
a negative integer, syntax), name-value pairs, whole maps (empty, one, several), ToString of a
map, and the Syntax Value/Coe instances. -/

#eval show CoreM Unit from do
  let stx ← `(term| f x)
  let vals : List DataValue := [.ofString "a\"b\n", .ofBool true, .ofBool false, .ofName `x.«y z»,
    .ofNat 42, .ofInt (-7), .ofInt 3, .ofSyntax stx]
  for v in vals do
    IO.println (format v)
  IO.println (format ((`opt, DataValue.ofNat 1) : Name × DataValue))
  let m : KVMap := {}
  IO.println (format m)
  let m := m.insert `a (.ofNat 1)
  IO.println (format m)
  let m := (m.insert `b (.ofBool true)).insert `c.d (.ofString "s")
  IO.println (format m)
  IO.println (toString m)
  IO.println ((KVMap.Value.ofDataValue? (DataValue.ofSyntax stx) : Option Syntax).isSome)
  IO.println ((KVMap.Value.ofDataValue? (DataValue.ofNat 1) : Option Syntax).isSome)
  let dv : DataValue := stx.raw
  IO.println (format dv)
