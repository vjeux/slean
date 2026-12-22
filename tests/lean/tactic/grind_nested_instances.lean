/-! `grind` instantiates two local hypotheses 255 times each, at terms nested in each other, in a
term graph of thousands of nodes. Each change to the graph must cost what it changes: rebuilding
the graph after every change (as `grind`'s own arithmetic solvers, taken for a user's, made it do)
takes minutes. Reduced from Mathlib's `Equiv.Perm.fst_prodExtendRight`. -/

universe u v

@[grind] def LeftInv {α : Sort u} {β : Sort v} (g : β → α) (f : α → β) : Prop := ∀ x, g (f x) = x
@[grind] def RightInv {α : Sort u} {β : Sort v} (g : β → α) (f : α → β) : Prop := LeftInv f g

structure Equiv (α : Sort u) (β : Sort v) where
  toFun : α → β
  invFun : β → α
  left_inv : LeftInv invFun toFun
  right_inv : RightInv invFun toFun

abbrev Perm (α : Sort u) := Equiv α α

namespace Equiv
variable {α : Sort u} {β : Sort v}

instance : CoeFun (Equiv α β) (fun _ => α → β) := ⟨toFun⟩

def symm (e : Equiv α β) : Equiv β α := ⟨e.invFun, e.toFun, e.right_inv, e.left_inv⟩
@[grind =] theorem symm_apply_apply (e : Equiv α β) (x : α) : e.symm (e x) = x := e.left_inv x
@[grind =] theorem apply_symm_apply (e : Equiv α β) (x : β) : e (e.symm x) = x := e.right_inv x
end Equiv

variable {α₁ β₁ : Type u} [DecidableEq α₁]

def prodExtendRight (a : α₁) (e : Perm β₁) : Perm (α₁ × β₁) where
  toFun ab := if ab.fst = a then (a, e ab.snd) else ab
  invFun ab := if ab.fst = a then (a, e.symm ab.snd) else ab
  left_inv := by grind
  right_inv := by grind

theorem fst_prodExtendRight (a : α₁) (e : Perm β₁) (ab : α₁ × β₁) :
    (prodExtendRight a e ab).fst = ab.fst := by
  grind [prodExtendRight]
