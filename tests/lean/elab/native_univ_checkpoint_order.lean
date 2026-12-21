-- spec 027 FR28: Lean runs `universeConstraintsCheckpoint` (`processPostponed`) at the end of each
-- application (`elabApp`), `|>.` (`elabPipeProj`), `∀` and dependent arrow (`elabBinders`), and
-- before a `let`'s body (`elabBindersEx`): `?u + 1 =?= imax (?a + 1) ?b` postponed in the middle
-- `apply` is solved there once `?b := v + 1`, while `?a` waits for `s`: `max v ?a`, so
-- `Stream'.apply.{max v u, …}`. The native elaborator solved it after `s` assigned `?a := u`:
-- `max u v` (Mathlib's `Stream'.composition`, found by the tactics track).
universe u v w
def Stream' (α : Type u) := Nat → α
namespace Stream'
def pure (a : α) : Stream' α := fun _ => a
def apply {α : Type u} {β : Type v} (f : Stream' (α → β)) (s : Stream' α) : Stream' β :=
  fun n => f n (s n)
infixl:75 " ⊛ " => apply
theorem composition {α : Type u} {β : Type v} {δ : Type w} (g : Stream' (β → δ))
    (f : Stream' (α → β)) (s : Stream' α) :
    pure Function.comp ⊛ g ⊛ f ⊛ s = g ⊛ (f ⊛ s) := rfl
set_option pp.universes true in
#print composition
set_option pp.universes true
#check fun {α : Type u} {β : Type v} {δ : Type w} (g : Stream' (β → δ)) (f : Stream' (α → β))
  (s : Stream' α) => apply (apply (apply (pure Function.comp) g) f) s
#check fun {α : Type u} {β : Type v} {δ : Type w} (g : Stream' (β → δ)) (f : Stream' (α → β))
  (s : Stream' α) => let h := apply (apply (pure Function.comp) g) f; apply h s
#check fun {α : Type u} {β : Type v} {δ : Type w} (g : Stream' (β → δ)) (f : Stream' (α → β))
  (s : Stream' α) => (pure Function.comp |>.apply g |>.apply f |>.apply s)
end Stream'
