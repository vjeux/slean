module
prelude
public import Init.NotationExtra

/-!
spec 036 FR5 (Layer 2): `module` + `prelude` inductive `SizeOf` generation without
`Init.Data.Bool` (`Bool.xor` absent from env). Regression caught by `google/anneal`.
-/

public inductive Width where
  | w8 | w16 | w32 | w64
