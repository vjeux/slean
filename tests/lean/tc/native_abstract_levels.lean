/-! spec 020 FR10: native type class resolution rebuilds the universe levels of its answers and
table keys as Lean's `abstractMVars` and `mkTableKey` do (`updateMax!`, which applies
`simpLevelMax'` even when neither side changed): the goal `CoeFun (MyEquiv.{max 1 (?v+1), …} …)`
(an `instantiateMVars` form, `?u := 0` in `max (?u+1) (?v+1)`) gives an answer whose `MyEquiv` has
levels `?v+1`, as in Lean. -/

universe u v w

structure MyEquiv (α : Sort u) (β : Sort v) where
  toFun : α → β

class MyFunLike (F : Sort u) (α : outParam (Sort v)) (β : outParam (Sort w)) where
  coe : F → α → β

instance MyFunLike.toCoeFun {F : Sort u} {α : Sort v} {β : Sort w} [MyFunLike F α β] :
    CoeFun F (fun _ => α → β) := ⟨MyFunLike.coe⟩

instance {α : Sort u} {β : Sort v} : MyFunLike (MyEquiv α β) α β := ⟨MyEquiv.toFun⟩

def ofFn {ι : Type u} {α : Type v} : MyEquiv (ι → α) (ι → α) := ⟨id⟩

section
variable {X : Type v} (x : X)
set_option pp.universes true
set_option pp.explicit true
#check (ofFn (ι := Nat)) (fun _ => x)
end
