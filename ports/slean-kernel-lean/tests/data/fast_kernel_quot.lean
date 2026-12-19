-- The quotient package declared by the fast kernel on `addDecl` (spec 014 FR15): `init_quot`
-- after an `Eq` of the expected type, then declarations that need its four constants (and the
-- kernel's reduction of `Quot.lift` on `Quot.mk`).
prelude
universe u
inductive Eq {α : Sort u} : α → α → Prop where
  | refl (a : α) : Eq a a
init_quot
noncomputable def fkMk {α : Sort u} (r : α → α → Prop) (a : α) : Quot r := Quot.mk r a
theorem fkInd {α : Sort u} {r : α → α → Prop} {β : Quot r → Prop} (h : ∀ a, β (Quot.mk r a))
    (q : Quot r) : β q := Quot.ind h q
theorem fkLift {α : Sort u} (r : α → α → Prop) (f : α → α) (h : ∀ a b, r a b → Eq (f a) (f b))
    (a : α) : Eq (Quot.lift f h (Quot.mk r a)) (f a) := Eq.refl (f a)
