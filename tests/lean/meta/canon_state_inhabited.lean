import Lean
open Lean Meta

/-! Canonicalizer's `Inhabited State` instance (through `evalConst`, so its object runs) against
Lean: an empty state that `CanonM` runs from, canonicalizing a term and its unfolded form. -/

unsafe def test : MetaM Unit := do
  let inst ← IO.ofExcept <| (← getEnv).evalConst (Inhabited Canonicalizer.State) (← getOptions) ``Canonicalizer.instInhabitedState
  let s := inst.default
  IO.println s!"{s.cache.size} {s.keyToExprs.size}"
  let a := mkApp2 (mkConst ``Nat.add) (mkNatLit 1) (mkNatLit 2)
  let b := mkApp2 (mkConst ``Nat.add) (mkNatLit 1) (mkNatLit 2)
  let (ra, rb) ← (do return (← Canonicalizer.canon a, ← Canonicalizer.canon b) : Canonicalizer.CanonM _).run' .default s
  IO.println s!"{ra == a} {rb == a}"

#eval test
