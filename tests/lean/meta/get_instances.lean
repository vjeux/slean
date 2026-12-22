import Lean
open Lean Meta

/-! SynthInstance.getInstances against Lean: the global instances that may unify with a class
application (priority order, fresh universe levels), local instances of the class, and a
non-class type. -/

class MyC (α : Type) where x : α
instance (priority := low) lowNat : MyC Nat := ⟨0⟩
instance highNat : MyC Nat := ⟨1⟩
instance anyList (α : Type) : MyC (List α) := ⟨[]⟩

#eval show MetaM Unit from do
  let insts ← SynthInstance.getInstances (← mkAppM ``MyC #[mkConst ``Nat])
  IO.println s!"{← insts.mapM fun i => return s!"{← ppExpr i.val} {i.synthOrder}"}"
  withLocalDecl `inst .instImplicit (← mkAppM ``MyC #[mkConst ``Nat]) fun _ => do
    let insts ← SynthInstance.getInstances (← mkAppM ``MyC #[mkConst ``Nat])
    IO.println s!"{← insts.mapM fun i => return s!"{← ppExpr i.val}"}"
  try discard <| SynthInstance.getInstances (mkConst ``Nat)
  catch e => IO.println s!"error: {← e.toMessageData.toString}"
