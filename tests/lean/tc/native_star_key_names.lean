import Lean

/-!
spec 023 FR83: native type class resolution works out the key of an argument whose discrimination
tree edge is a star, as Lean's `getUnify` does (`getUnifyKeyArgs` before `visitStar`): reducing
`g 1` (smart unfolding through `g`'s `match`) takes the generator's names, so resolving `C (g 1) 0`
takes Lean's names, though any argument matches the instance's star.
-/

open Lean Meta

@[reducible] def g : Nat → List Nat
  | 0 => []
  | n + 1 => n :: g n

class C (l : List Nat) (n : Nat) : Prop

instance instC (l : List Nat) : C l 0 := ⟨⟩

/-- The names resolving `type` takes from the generator, and whether it found an instance. -/
def names (type : Expr) : MetaM (Nat × Bool) := do
  let before ← mkFreshId
  let r ← synthInstance? type
  let after ← mkFreshId
  match before, after with
  | .num _ a, .num _ b => return (b - a - 1, r.isSome)
  | _, _ => throwError "unexpected names {before} {after}"

#eval show MetaM Unit from do
  let ty := mkApp2 (mkConst ``C) (mkApp (mkConst ``g) (mkNatLit 1)) (mkNatLit 0)
  IO.println s!"C (g 1) 0: {← names ty}"
