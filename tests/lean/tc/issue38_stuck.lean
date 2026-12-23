/-! GitHub #38, reported by easybandz777 with this file (spec 023 FR108): the instance `_slean_stuck : C` was taken for a search that is stuck, and `tricky` was `42`. The output is stock
Lean's. -/

class C where
  val : Nat

instance _slean_stuck : C := ⟨1⟩

def warm : Nat := (inferInstance : C).val

def tricky : Nat := by
  first
  | exact (inferInstance : C).val
  | exact 42

theorem boom : tricky = 42 := rfl

#print axioms boom
