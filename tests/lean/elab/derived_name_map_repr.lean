import Lean
/-!
spec 002 FR17: a derived `Repr` over a `NameMap` field (lean-derive's, through `Std.TreeMap`'s
`Repr`, which `NameMap`'s instance is): `LeanOptions` and `ModuleSetup`.
-/
open Lean

#eval repr ({ values := (∅ : NameMap LeanOptionValue) } : LeanOptions)
#eval repr ({ values := ((∅ : NameMap LeanOptionValue).insert `b (.ofBool true)).insert `a (.ofNat 3) } : LeanOptions)
#eval repr ({ name := `M } : ModuleSetup)
