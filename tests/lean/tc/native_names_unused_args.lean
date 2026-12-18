import Lean
/-!
spec 020 FR10: native type class resolution takes the generator's names Lean's search takes.
A subgoal made under a goal's binders it does not use (`∀ n, Foo Nat` for `Bar Nat n`) goes
through `removeUnusedArguments?`, whose `withLocalDeclD redf` takes one (`mkFreshFVarId`).
-/

class Foo (α : Type) where
  x : Nat

instance instFooNat : Foo Nat := ⟨1⟩

class Bar (α : Type) (n : Nat) : Prop

instance instBar {α : Type} [Foo α] (n : Nat) : Bar α n := ⟨⟩

open Lean Meta in
/-- The names a search for `type` takes from the generator. -/
def namesTaken (type : Expr) : MetaM Nat := do
  let before ← mkFreshId
  discard <| synthInstance type
  let after ← mkFreshId
  match before, after with
  | .num _ a, .num _ b => return b - a - 1
  | _, _ => throwError "unexpected names {before} {after}"

open Lean Meta in
#eval show MetaM Unit from do
  let bar := mkApp2 (mkConst ``Bar) (mkConst ``Nat) (mkBVar 0)
  IO.println (← namesTaken (mkForall `n .default (mkConst ``Nat) bar))
