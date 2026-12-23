import Lean
open Lean Elab Term Meta

/-! spec 027 FR28: `synthesizeInstMVarCore` on an instance metavariable already assigned (here by
`propagateExpectedType`: `mk h`'s `Foo.hom ?x ?y` against `k`'s `Foo.hom a b` assigns `[Bar ?α]`)
synthesizes an instance for its type and unifies it with the value, making no metavariable of its
own. Lean's `mvarCounter` counts every metavariable, and Mathlib's `TermCongr` holes record it in
the term (`MonoidalCategory.whiskerLeft_eqToHom`): the native search made one for the answer. -/

elab "ctr%" : term => do
  discard <| mkFreshTypeMVar
  return mkNatLit (← getMCtx).mvarCounter

class Foo (α : Type) where
  hom : α → α → Type

class Bar (α : Type) extends Foo α where
  idh : ∀ x, hom x x

def mk {α : Type} [Bar α] {x y : α} (p : x = y) : Foo.hom x y := sorry

theorem r1 {α : Type} [Bar α] {a b : α} (h : a = b) (k : Foo.hom a b → Nat) :
    (k (mk h), ctr%) = (k (mk h), ctr%) := sorry

#print r1
