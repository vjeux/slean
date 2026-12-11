import Lean
/-!
Closed terms stay shared (spec 002 FR16): the constants, names and strings Lean's builders return
from literals (`mkNatLit`'s `OfNat.ofNat` and `Nat`, `Literal.type`, `mkSimpleThunk`'s `Unit`, the
`Nat`/`Int` operator functions) are the same objects on every
call, so `Expr.numObjs`, which counts distinct objects, sees Lean's sharing.
-/
open Lean

def lits : List Expr := [mkNatLit 1, mkNatLit 2, mkStrLit "a", mkRawNatLit 3]

#eval show IO _ from do
  -- the two numerals share `OfNat.ofNat` and `Nat`; the literal types share `Nat` and `String`
  let e := mkAppN (mkConst `f) (lits.toArray ++ lits.toArray.map fun l =>
    match l with | .lit v => v.type | e => e)
  return (← e.numObjs, ← e.numApps)

#eval show IO _ from do
  let e := mkAppN (mkConst `g) #[mkNatAdd (mkNatLit 1) (mkNatLit 2), mkNatMul (mkNatLit 3) (mkNatLit 4),
    mkNatSub (mkNatLit 5) (mkNatLit 6), mkNatPow (mkNatLit 7) (mkNatLit 8), mkNatLE (mkNatLit 1) (mkNatLit 2),
    mkNatEq (mkNatLit 1) (mkNatLit 2), mkNatSucc (mkNatLit 0), mkPropEq (mkConst ``True) (mkConst ``False)]
  return (← e.numObjs, ← e.numApps)

#eval show IO _ from do
  let e := mkAppN (mkConst `h) #[mkIntAdd (mkIntLit 1) (mkIntLit (-2)), mkIntMul (mkIntLit 3) (mkIntLit 4),
    mkIntSub (mkIntLit 5) (mkIntLit 6), mkIntDiv (mkIntLit 7) (mkIntLit 8), mkIntMod (mkIntLit 9) (mkIntLit 10),
    mkIntPowNat (mkIntLit 2) (mkNatLit 3), mkIntNatCast (mkNatLit 4), mkIntLE (mkIntLit 1) (mkIntLit 2),
    mkIntLT (mkIntLit 1) (mkIntLit 2), mkIntEq (mkIntLit 1) (mkIntLit 2), mkIntDvd (mkIntLit 3) (mkIntLit 9)]
  return (← e.numObjs, ← e.numApps)

#eval show IO _ from do
  let e := mkAppN (mkConst `k) #[mkSimpleThunk (mkConst ``Nat), mkSimpleThunkType (mkConst ``Nat),
    mkNot (mkConst ``True), mkOr (mkConst ``True) (mkConst ``True), mkAnd (mkConst ``True) (mkConst ``True),
    mkAndN [], mkAndN [], mkIff (mkConst ``True) (mkConst ``True), mkEM (mkConst ``True),
    mkDecIsTrue (mkConst ``True) (mkConst ``True.intro), mkDecIsFalse (mkConst ``False) (mkConst `p)]
  return (← e.numObjs, ← e.numApps)
