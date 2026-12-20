-- Regression test for spec 027 FR26 / Lean/Meta/Tactic/Grind/EMatch.lean:204:
-- `matchGroundPattern` must use `withReducibleAndInstances` (`.instances` transparency),
-- NOT `Sym.isDefEqI` (`.implicit` in v4.36, which unfolds `[implicit_reducible]` `Nat.sub`
-- 2048 times on `Batteries.Data.Fin.Coding.encodeChar` and blows `maxRecDepth`).

@[grind .] theorem toNat_le_max (c : Char) : c.toNat ≤ 0x10FFFF := by
  match c.valid with
  | .inl h => simp only [Char.toNat_val] at h; grind
  | .inr ⟨_, h⟩ => simp only [Char.toNat_val] at h; grind

@[grind .] theorem toNat_not_surrogate (c : Char) : c.toNat < 0xD800 ∨ 0xDFFF < c.toNat := by
  match c.valid with
  | .inl h => simp only [Char.toNat_val] at h; grind
  | .inr ⟨h, _⟩ => simp only [Char.toNat_val] at h; grind

def encodeChar (c : Char) : Fin (0x10FFFF - 0xDFFF + 0xD800) :=
  if _ : c.toNat < 0xD800 then
    ⟨c.toNat, by grind⟩
  else
    ⟨c.toNat - (0xDFFF + 1 - 0xD800), by cases c; grind [Char.toNat]⟩
