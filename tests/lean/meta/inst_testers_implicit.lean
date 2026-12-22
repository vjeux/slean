import Lean
open Lean Meta

/-! `DefEq.isInst*Nat`/`Int` compare with `isDefEqI`, which runs at `implicit` transparency: an
`[implicit_reducible]` alias of the instance is recognized, a plain definition is not. -/

@[implicit_reducible] def myAddNat : Add Nat := instAddNat
def myAddNatPlain : Add Nat := instAddNat
@[implicit_reducible] def myAddInt : Add Int := Int.instAdd
@[implicit_reducible] def myLTInt : LT Int := Int.instLTInt

#eval show MetaM Unit from do
  IO.println s!"{← DefEq.isInstAddNat (mkConst ``myAddNat)} {← DefEq.isInstAddNat (mkConst ``myAddNatPlain)}"
  IO.println s!"{← DefEq.isInstAddInt (mkConst ``myAddInt)} {← DefEq.isInstLTInt (mkConst ``myLTInt)}"
  IO.println s!"{← Structural.isInstAddInt (mkConst ``myAddInt)} {← Structural.isInstAddInt (mkConst ``Int.instAdd)}"
