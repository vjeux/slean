import Lean
open Lean Meta

/-! addInstanceEntry's DiscrTree insertion (the values' `BEq InstanceEntry`, `e₁.val == e₂.val`)
against Lean: re-adding an instance replaces its entry at the same keys instead of duplicating
it, while distinct instances at the same keys accumulate in order. -/

class C (α : Type) where x : Nat
@[instance_reducible] def i1 : C Nat := ⟨1⟩
@[instance_reducible] def i2 : C Nat := ⟨2⟩
@[instance_reducible] def i3 : C Nat := ⟨3⟩
attribute [instance] i1
attribute [instance] i2
attribute [instance 10] i1
attribute [local instance 2000] i3

#eval show MetaM Unit from do
  let d ← getGlobalInstancesIndex
  let insts ← d.getUnify (← mkAppM ``C #[mkConst ``Nat]) {}
  IO.println (insts.map (fun e => (e.val, e.priority)))
  IO.println (C.x Nat)

example : C.x Nat = 3 := rfl
