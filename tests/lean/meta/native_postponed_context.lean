/-!
spec 027 FR20: a universe constraint an isDefEq inside a native question postpones (a type class
resolution's) keeps that isDefEq's two sides (`Meta.Context.defEqCtx?`), which its stuck error
names (`while trying to unify`). The output is reference Lean's.
-/

-- Reduced from Lean's tests/elab/2283.lean (Mathlib's limits), the instance's first universe free.

class Category.{v, u} (obj : Type u) : Type max u (v + 1) where

structure Functor' (C : Type u₁) [Category.{v₁} C] (D : Type u₂) [Category.{v₂} D] :
    Type max v₁ v₂ u₁ u₂ where

instance : Category (Type u) := sorry

section

variable {J : Type u₁} [Category.{v₁} J] {C : Type u} [Category.{v} C]

class HasLimit (F : Functor' J C) : Prop where
class HasLimitsOfSize (C : Type u) [Category.{v} C] : Prop where
  has_limit : ∀ (J : Type u₁) [Category.{v₁} J] (F : Functor' J C), HasLimit F

instance {J : Type u₁} [Category.{v₁} J] [HasLimitsOfSize.{w, u₁} C] (F : Functor' J C) :
    HasLimit F :=
  sorry

def limit (F : Functor' J C) [HasLimit F] : C := sorry

end

instance hasLimitsOfSize : HasLimitsOfSize.{v} (Type max v u) := sorry

set_option pp.mvars false in
example {C : Type v} [Category.{v} C] (f : Functor' C (Type max v u)) (x : limit f) : x = x :=
  rfl
