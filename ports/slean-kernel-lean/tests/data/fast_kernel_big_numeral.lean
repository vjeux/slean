import Lean

/-! A declaration whose terms hold a numeral of some 2 M bits: decoded for the fast kernel from its
limbs, in milliseconds (through decimal text, it took seconds; Mathlib's `norm_num` on
`2 ^ 2 ^ 25 % (2 ^ 25 - 1)` writes one of 33 M bits). -/

open Lean Elab Term in
elab "fkBigNumeral" : term => return mkRawNatLit (2 ^ 2 ^ 21 + 12345)

theorem fkBigNumeralRfl : (fkBigNumeral : Nat) = fkBigNumeral := rfl

theorem fkBigNumeralMod : (fkBigNumeral : Nat) % 1000 = 841 := by decide +kernel
