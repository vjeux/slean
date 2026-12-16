import Lean
open Lean Meta Elab Term

/-! Meta.LitValues: `litToCtor` on `Nat`, `Int` and `Fin` literals, `getLitValueModulus?`,
`getFinValue?`/`getBitVecValue?`, and the raw/string recognizers. -/

def elabE (stx : TSyntax `term) : TermElabM Expr := do
  let e ← elabTerm stx none
  synthesizeSyntheticMVarsNoPostponing
  instantiateMVars e

#eval show TermElabM Unit from do
  for stx in [← `((0 : Nat)), ← `((5 : Nat)), ← `((-3 : Int)), ← `((2 : Int)), ← `((3 : Fin 5)), ← `((7 : Fin 5)), ← `("s")] do
    let e ← elabE stx
    IO.println s!"{← ppExpr (← litToCtor e)}"
  for stx in [← `(Fin 5), ← `(BitVec 3), ← `(UInt8), ← `(Int64), ← `(Nat)] do
    let t ← elabE stx
    IO.println s!"{← getLitValueModulus? t}"
  let f ← elabE (← `((7 : Fin 5)))
  IO.println s!"{(← getFinValue? f).map fun ⟨n, v⟩ => (n, v.val)}"
  let b ← elabE (← `((10 : BitVec 3)))
  IO.println s!"{(← getBitVecValue? b).map fun ⟨n, v⟩ => (n, v.toNat)}"
  let b2 ← elabE (← `(BitVec.ofNat 4 20))
  IO.println s!"{(← getBitVecValue? b2).map fun ⟨n, v⟩ => (n, v.toNat)}"
  IO.println s!"{getRawNatValue? (mkRawNatLit 9)} {getStringValue? (mkStrLit "x")} {getRawNatValue? (mkNatLit 9)}"
