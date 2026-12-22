import Lean

/-!
spec 023 FR83: a resolution nested in the instance index's lookup (`getUnify`'s reduction of an
argument: smart unfolding's match stuck on a pending instance, resolved by `synthPending`) is
answered as Lean answers it; the native engine, whose lookup holds the index, declines the
question.
-/

open Lean Meta

class Foo (α : Type) where
  val : Nat

instance : Foo Nat := ⟨0⟩

@[reducible] def k : Nat → Nat
  | 0 => 1
  | n + 1 => k n

@[reducible] def h (α : Type) [inst : Foo α] : Nat := k inst.val

class C (n : Nat) : Prop

instance : C 1 := ⟨⟩

#eval show MetaM Unit from do
  let fooNat := mkApp (mkConst ``Foo) (mkConst ``Nat)
  let i ← mkFreshExprMVar fooNat (kind := .synthetic)
  let ty := mkApp (mkConst ``C) (mkApp2 (mkConst ``h) (mkConst ``Nat) i)
  let r ← try
      pure s!"{(← synthInstance? ty).isSome}"
    catch _ => pure "stuck"
  IO.println s!"C (h Nat ?i): {r}"
