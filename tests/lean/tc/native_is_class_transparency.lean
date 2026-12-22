import Lean

/-!
spec 023 FR83: the native `isClass?` takes a definition at the head of a type as Lean's
`isClassQuickConst?` does (`getConstTemp?`): below `default` transparency only a reducible one may
unfold, so `Nat → D Nat` (`D` a plain definition) is no class at once, without
`isClassExpensive?`'s telescope. Resolving `(Nat → D Nat) → C Nat` adds the binder as a local
instance candidate under `instances` transparency, taking Lean's names.
-/

open Lean Meta

def D (α : Type) : Type := α

class C (α : Type) : Prop

instance : C Nat := ⟨⟩

/-- The names resolving `type` takes from the generator, and whether it found an instance. -/
def names (type : Expr) : MetaM (Nat × Bool) := do
  let before ← mkFreshId
  let r ← synthInstance? type
  let after ← mkFreshId
  match before, after with
  | .num _ a, .num _ b => return (b - a - 1, r.isSome)
  | _, _ => throwError "unexpected names {before} {after}"

#eval show MetaM Unit from do
  let nat := mkConst ``Nat
  let f := mkForall `x .default nat (mkApp (mkConst ``D) nat)
  let ty := mkForall `f .default f (mkApp (mkConst ``C) nat)
  IO.println s!"(Nat → D Nat) → C Nat: {← names ty}"
