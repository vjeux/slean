-- #10: premature closing of dependent Pi binder must not alias distinct binders of equal domain
def F (a : Nat) : Type 1 := (b : Nat) → (if a = b then Type else Prop)
theorem bad : (∀ (x : Nat), F x) = (∀ (x : Nat), (y : Nat) → Type) := rfl
