import Lean
open Lean Meta Elab Term

/-! normLitValue against Lean: literals of each recognized type rebuilt in their standard
encoding (raw literals and instance-built terms), and terms left as they are (floats,
non-literals). -/

#eval show TermElabM Unit from do
  let raw : List Expr := [mkRawNatLit 5, mkApp3 (mkConst ``OfNat.ofNat [0]) (mkConst ``Nat) (mkRawNatLit 3) (mkApp (mkConst ``instOfNatNat) (mkRawNatLit 3))]
  for e in raw do
    let r ← normLitValue e
    IO.println s!"{← ppExpr e} ↦ {← ppExpr r} ({r.ctorName})"
  for t in [← `((-3 : Int)), ← `((2 : Fin 5)), ← `((5#4 : BitVec 4)), ← `("s"), ← `('c'),
            ← `((2 : UInt8)), ← `((3 : UInt16)), ← `((4 : UInt32)), ← `((9 : UInt64)), ← `((1.5 : Float)),
            ← `(Nat.succ 1)] do
    let e ← elabTerm t none
    synthesizeSyntheticMVarsNoPostponing
    let r ← normLitValue e
    IO.println s!"{← ppExpr e} ↦ {← ppExpr r} same={r == (← instantiateMVars e)}"
