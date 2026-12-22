import Lean

/-!
spec 036 FR5 Layer 2 (v4.35): `Meta.isDefEqI` checks at `.instances` transparency on v4.35
(`withReducibleAndInstances`, Lean/Meta/Basic.lean), so it does not unfold an
`[implicit_reducible]` definition; v4.36 moved it to `withImplicit`. slean ran v4.36's on v4.35,
and compiled v4.35 callers such as grind's canonicalizer saw instances made defeq that v4.35
keeps apart (grh-compact's AppellHumbert.lean:89 `grind` failed).
-/
open Lean Meta

@[implicit_reducible] def fiveImplicit : Nat := 5

@[reducible] def fiveReducible : Nat := 5

#eval show MetaM Unit from do
  IO.println s!"implicit_reducible: {← isDefEqI (mkConst ``fiveImplicit) (mkNatLit 5)}"
  IO.println s!"reducible: {← isDefEqI (mkConst ``fiveReducible) (mkNatLit 5)}"
  IO.println s!"withImplicit: {← withImplicit <| isDefEq (mkConst ``fiveImplicit) (mkNatLit 5)}"
