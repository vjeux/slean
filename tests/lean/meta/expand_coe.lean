import Lean
open Lean Meta

/-! expandCoe against Lean: a coercion synthesized for Nat → Int unfolded (with the instances it
collects), a user `Coe` instance chained through `CoeT`, and a term without coercions. -/

structure Wrap where
  n : Nat

instance : Coe Wrap Nat := ⟨Wrap.n⟩

def showCoe (e : MetaM Expr) : MetaM Unit := do
  let e ← e
  let (e', ns) ← expandCoe e
  IO.println s!"{← ppExpr e'} {ns}"

#eval show MetaM Unit from do
  let natTy := mkConst ``Nat
  let intTy := mkConst ``Int
  let x := mkNatLit 3
  let inst ← synthInstance (mkApp3 (mkConst ``CoeT [1, 1]) natTy x intTy)
  showCoe (pure (mkApp4 (mkConst ``CoeT.coe [1, 1]) natTy x intTy inst))
  withLocalDeclD `w (mkConst ``Wrap) fun w => do
    let inst ← synthInstance (mkApp3 (mkConst ``CoeT [1, 1]) (mkConst ``Wrap) w natTy)
    showCoe (pure (mkApp4 (mkConst ``CoeT.coe [1, 1]) (mkConst ``Wrap) w natTy inst))
  showCoe (pure (mkApp2 (mkConst ``Nat.add) x x))
