-- spec 014 FR15: the constants a check loads come without their definitions' values, which the
-- fast kernel asks for when it unfolds one.

def fkDouble (n : Nat) : Nat := n + n

def fkUnused (n : Nat) : Nat := n * n + 1

/-- Unfolds `fkDouble`: its value is asked for. -/
theorem fkUnfolds : fkDouble 2 = 4 := rfl

/-- Needs `fkUnused`'s type only: its value is never asked for. -/
theorem fkTypeOnly : fkUnused = fkUnused := rfl
