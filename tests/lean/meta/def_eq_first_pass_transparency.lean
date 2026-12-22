import Lean

/-! `isDefEqArgsFirstPass` compares an implicit argument that is an unassigned metavariable at
once. Up to Lean v4.34.1 it does so at the current transparency; from v4.35.0 on it raises it to
`implicit`, as the second pass does. Here the other side is a definition that drops the
metavariable, so the two unify only where the definition unfolds. -/

@[implicit_reducible] def five (_ : Nat) : Nat := 5
@[instance_reducible] def six (_ : Nat) : Nat := 6
@[reducible] def seven (_ : Nat) : Nat := 7
def imp {n : Nat} (m : Nat) : Nat := n + m

class Cl (n : Nat) where
  x : Nat
@[implicit_reducible] def oneInst (_ : Cl 1) : Cl 1 := ⟨1⟩
def val (n : Nat) [Cl n] : Nat := Cl.x n

open Lean Meta in
run_meta
  for (name, t) in [("reducible", TransparencyMode.reducible), ("instances", .instances),
      ("implicit", .implicit), ("default", .default)] do
    for f in [``five, ``six, ``seven] do
      let n ← mkFreshExprMVar (mkConst ``Nat)
      let a := mkApp2 (mkConst ``imp) n (mkNatLit 1)
      let b := mkApp2 (mkConst ``imp) (mkApp (mkConst f) n) (mkNatLit 1)
      logInfo m!"{f} at {name}: {← withTransparency t <| isDefEq a b}"
    let c ← mkFreshExprMVar (mkApp (mkConst ``Cl) (mkNatLit 1))
    let a := mkApp2 (mkConst ``val) (mkNatLit 1) c
    let b := mkApp2 (mkConst ``val) (mkNatLit 1) (mkApp (mkConst ``oneInst) c)
    logInfo m!"oneInst at {name}: {← withTransparency t <| isDefEq a b}"
