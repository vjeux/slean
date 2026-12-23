-- spec 023 FR114: `binrel%` over operands whose types differ only by universe metavariables
-- (`card o₁ ≤ card o₂` over `{o₁ o₂ : OT}`, from Mathlib's `Order/Types/Arithmetic.lean`): Lean's
-- `analyze` compares them under `withNewMCtxDepth`, finds them different there and asks `hasCoe`,
-- which records `Init.Coe` (the identity `instCoeT`) as an extra module use of the module, in the
-- statement (public) and in a proof (private). The native `binrel%` declines on them, so the
-- module's `extraModUses` are stock Lean's.
module

universe u

public structure OT : Type (u+1) where
  α : Type u

public structure Card : Type (u+1) where
  c : Type u

public instance : LE Card.{u} := ⟨fun _ _ => True⟩
public instance : LE OT.{u} := ⟨fun _ _ => True⟩

public def card (o : OT.{u}) : Card.{u} := ⟨o.α⟩

public theorem card_mono {o₁ o₂ : OT} : o₁ ≤ o₂ → card o₁ ≤ card o₂ := fun _ => trivial

public theorem card_le_card {o₁ o₂ : OT} : card o₁ ≤ card o₂ := by
  have h : ∀ {a b : OT}, card a ≤ card b := fun {_ _} => trivial
  exact h
