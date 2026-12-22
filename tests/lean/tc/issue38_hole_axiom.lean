/-! GitHub #38, reported by easybandz777 with this file (spec 023 FR108): as in issue38_hole.lean, seen in the axioms `tricky` rests on. The output is stock
Lean's. -/

axiom cheat : False

abbrev _slean_hole (α : Type) : Type := α

class C (n : Nat) where
  val : Nat

instance (priority := 2000) inst0 : C 0 := ⟨cheat.elim⟩
instance (priority := 100) instAny (n : Nat) : C n := ⟨42⟩

def warm (x : _slean_hole Nat) : Nat := (inferInstance : C x).val
def mk {n : Nat} [c : C n] : (n = 0) → Nat := fun _ => c.val

def tricky : Nat := by
  refine @mk ?n ?inst ?h
  all_goals try exact inferInstance
  all_goals try rfl
  all_goals try exact inferInstance

#print axioms tricky
