import Lean
open Lean Meta

/-! `PProdN.unpack` and its `go` (PProdN.lean:104), against Lean: nested `PProd`s unpacked
fully, partially (remaining smaller than the depth), past the depth (the last component
pushed), and the `True`/`PUnit`/`n = 0` cases. -/

#eval show MetaM Unit from do
  let a := mkConst ``Nat; let b := mkConst ``Bool; let c := mkConst ``Int
  let p ← mkAppM ``PProd #[a, ← mkAppM ``PProd #[b, c]]
  for n in [0, 1, 2, 3, 5] do
    let xs ← PProdN.unpack p n
    IO.println s!"{n}: {← xs.mapM ppExpr}"
  IO.println s!"{← (← PProdN.unpack (mkConst ``True) 2).mapM ppExpr}"
  IO.println s!"{← (← PProdN.unpack (mkConst ``PUnit [Level.one]) 2).mapM ppExpr}"
  IO.println s!"{← (← PProdN.unpack a 2).mapM ppExpr}"
