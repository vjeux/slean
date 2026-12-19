import Lean
open Lean Linter.CodeQuality

/-!
spec 002 FR17: derived `ToJson` over `Float` and `Std.TreeMap String Float` fields (lean-types'
derive_hand.rs): Lsp `Color`/`ColorInformation` (exported from slean-data) and
`Lean.Linter.CodeQuality.Value`/`Entry` (tactic-meta's ask; exported once a crate defines their
module). `Float.toJson` goes through `toString` (six decimals): NaN and the infinities are strings,
`-0.0` is `0`.
-/

#eval toJson (Value.scalar 1.5)
#eval toJson (Value.scalar (-2.25))
#eval toJson (Value.scalar 0.0)
#eval toJson (Value.scalar (-0.0))
#eval toJson (Value.scalar (0.0 / 0.0))
#eval toJson (Value.scalar (1.0 / 0.0))
#eval toJson (Value.scalar (-1.0 / 0.0))
#eval toJson (Value.scalar 1e-7)
#eval toJson (Value.scalar 123456789012345678901234567890.0)
#eval toJson (Value.scalar 0.1)
#eval toJson (Value.dict (Std.TreeMap.ofList [("b", 2.25), ("a", 1.0), ("c", -3.5)] compare))
#eval toJson (Value.dict ∅)
#eval toJson ({ name := "n", source := .declaration `M `d, value := .scalar 4.0 } : Entry)
#eval toJson ({ red := 0.5, green := 1.0, blue := 0.0, alpha := -0.25 } : Lsp.Color)
#eval toJson ({ red := 0.0 / 0.0, green := 1.0 / 0.0, blue := 1e-9, alpha := 3.14159265358979 } : Lsp.Color)
#eval toJson ({ range := ⟨⟨1, 2⟩, ⟨3, 4⟩⟩, color := { red := 0.1, green := 0.2, blue := 0.3, alpha := 1e20 } } : Lsp.ColorInformation)
