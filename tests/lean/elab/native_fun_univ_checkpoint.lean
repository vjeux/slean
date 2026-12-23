-- Regression test for spec 023 FR114:
-- `processPostponed` runs (`universeConstraintsCheckpoint`) when a
-- `fun`, a parenthesized term and the like contain an application, an access or a `∀`: Lean's
-- `elabApp`/`elabPipeProj`/`elabBinders`. Otherwise postponed universe constraints such as
-- `?u + 1 =?= max 1 (u + 1)` remain unsolved after `elabTerm(..., mayPostpone := true)` inside
-- `simpa` (`Mathlib.Data.Set.Card.le_encard_iff_exists_fin_injective`).

def myCard.{u} (_α : Type u) : Nat := 0

theorem myCard_le.{u, v} {α : Type u} {β : Type v} (f : α → β)
    (_h : ∀ a b, f a = f b → a = b) : myCard α ≤ myCard β := Nat.le_refl 0

def myEncard.{u} {α : Type u} (p : α → Prop) : Nat := myCard { x // p x }

theorem my_card_coe_eq.{u} {α : Type u} (p : α → Prop) :
    myCard { x // p x } = myEncard p := rfl

theorem card_le_of_inj.{u} {α : Type u} (p : α → Prop) (n : Nat)
    (f : Fin n → α) (hf : ∀ i, p (f i)) (hfi : ∀ a b, f a = f b → a = b) :
    myCard (Fin n) ≤ myEncard p := by
  simpa only [my_card_coe_eq] using
    myCard_le (f := fun i : Fin n => ⟨f i, hf i⟩) (fun _ _ hi => hfi _ _ (Subtype.ext_iff.mp hi))
