/-! spec 027 FR28: the native elaborator numbers the universe metavariables of `c.{_, _, v}`'s
holes as `elabExplicitUnivs` does, right to left (a `foldrM`). `Level.normalize` sorts
metavariables by that numbering, so the other order put `v` beside `v + 1`, and instantiation
merged them: `HasP.{max (v + 1) u}` where Lean keeps `HasP.{max (max (v + 1) u) v}` (Mathlib's
`PresheafedSpace.{_, _, v} C`). -/
universe v u
class Cat (C : Type u) where
  hom : C → C → Type v
structure PS.{v₁, u₁, w₁} (C : Type u₁) [Cat.{v₁} C] : Type (max (max (w₁ + 1) u₁) v₁) where
  x : C
  t : Type w₁
class HasP (C : Type u) : Prop where
  p : True
set_option pp.universes true
def tst {C : Type u} [Cat.{v} C] : Prop := HasP (PS.{_, _, v} C)
#print tst
