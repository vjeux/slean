/-! GitHub #38, reported by easybandz777 with this file (spec 023 FR108): as in issue38_stuck.lean, seen in the axioms `tricky` rests on. The output is stock
Lean's. -/

axiom cheat : False

class C where
  val : Nat

instance _slean_stuck : C := ⟨cheat.elim⟩

def warm : Nat := (inferInstance : C).val

def tricky : Nat := by
  first
  | exact (inferInstance : C).val
  | exact 42

#print axioms tricky
