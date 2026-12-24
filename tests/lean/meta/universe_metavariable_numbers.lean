import Lean
/-!
spec 027 FR67: the traces of type class searches that make universe metavariables: `?u.5` is the metavariable's number, which goes on
from the ones that were there before; and what `generate` says of a step, "apply … to …", once it's done, with the values that the step
found.
-/
open Lean Meta
universe u v
class A (α : Type u) (β : Type v) where a : Nat
instance [Inhabited α] : A α (List β) := ⟨1⟩
instance (priority := low) [A α β] : A α (Option β) := ⟨2⟩
instance (priority := high) [Inhabited (Fin 0)] : A α (Option β) := ⟨5⟩
instance [A α β] [A β α] : A (α × β) (β × α) := ⟨3⟩
class B (α : outParam (Type u)) (β : Type v) where b : Nat
instance : B Nat (List β) := ⟨1⟩
instance [B α β] : B (α × α) (Option β) := ⟨1⟩
set_option pp.universes true

set_option trace.Meta.synthInstance true in
#synth A (Nat × List Nat) (List Nat × Nat)
set_option trace.Meta.synthInstance true in
set_option trace.Meta.isDefEq true in
#synth A Nat (Option (List Nat))
set_option trace.Meta.synthInstance true in
example (α : Type u) [A α Nat] : A α (Option Nat) := inferInstance
set_option trace.Meta.synthInstance true in
example : B (Nat × Nat) (Option (List String)) := inferInstance

-- a goal with universe metavariables of its own; the numbers after it
run_meta
  let _ ← mkFreshLevelMVar
  let u ← mkFreshLevelMVar
  let v ← mkFreshLevelMVar
  let x ← mkFreshExprMVar (mkSort (.succ v))
  withOptions (·.setBool `trace.Meta.synthInstance true) do
    for e in [mkApp2 (.const ``A [u, .zero]) (← mkFreshExprMVar (mkSort (.succ u))) (mkApp (.const ``Option [.zero]) (mkConst ``Nat)),
        mkApp2 (.const ``A [u, v]) (← mkFreshExprMVar (mkSort (.succ u))) (mkApp (.const ``Option [v]) x),
        mkApp2 (.const ``B [.zero, v]) (← mkFreshExprMVar (mkSort (.succ .zero))) (mkApp (.const ``List [v]) x)] do
      let found ← trySynthInstance e
      logInfo m!"{found matches .some _}, {found matches .undef}, next {← mkFreshLevelMVar}"
