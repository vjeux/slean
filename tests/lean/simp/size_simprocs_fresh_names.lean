import Lean
open Lean Meta

/-! The `USize.reduceToNat`, `ISize.reduceToNatClampNeg` and `ISize.reduceToInt` simprocs build
their side condition with `mkLT`/`mkLE` (an instance synthesized), not `mkLt`/`mkLe` (`mkAppM`,
whose metavariables draw extra fresh names). The number of fresh names a `simp` call draws is
printed: a port drawing more desynchronized the name generator, and auxiliary names in
`.olean.private` files came out different (Reservoir's `lean4-scalar-arrays`). -/

-- spec 001 FR1: slean's output is Lean v4.36.0's, the state it threads included.

def simpFresh (e : Expr) : MetaM Unit := do
  let ctx ← Simp.mkContext {} (simpTheorems := #[]) (congrTheorems := ← getSimpCongrTheorems)
  let simprocs ← Simp.getSimprocs
  let n0 := (← getNGen).idx
  let (r, _) ← Meta.simp e ctx #[simprocs]
  let n1 := (← getNGen).idx
  IO.println s!"{← ppExpr r.expr}: proof {r.proof?.isSome}, {n1 - n0} fresh names"

run_meta do
  let usize := mkConst ``USize
  let isize := mkConst ``ISize
  let lit (ty : Expr) (n : Nat) : MetaM Expr := mkNumeral ty n
  simpFresh (mkApp (mkConst ``USize.toNat) (← lit usize 5))
  simpFresh (mkApp (mkConst ``USize.toNat) (← lit usize 4294967295))
  simpFresh (mkApp (mkConst ``ISize.toNatClampNeg) (← lit isize 7))
  simpFresh (mkApp (mkConst ``ISize.toNatClampNeg) (← mkAppM ``Neg.neg #[← lit isize 7]))
  simpFresh (mkApp (mkConst ``ISize.toInt) (← lit isize 9))
  simpFresh (mkApp (mkConst ``ISize.toInt) (← mkAppM ``Neg.neg #[← lit isize 9]))
