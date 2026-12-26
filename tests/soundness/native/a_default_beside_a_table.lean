module
import all Lean.Meta.Tactic.BVDecide.Counterexample
import Lean
open Lean Meta Std.Tactic.BVDecide Tactic.BVDecide Std.Sat

/-! spec 002 FR36: `reconstructCounterExample` looks for a variable's expression in a table with `get!`: without one it goes on with
`Expr`'s default, ``.const `_inhabitedExprDummy []``. slean up to 1.12.0 went on with `.bvar 0`. -/

/-- One input, bit 0 of variable 0; no table names an expression for that variable. -/
def input : Std.HashMap BVBit Nat := ({} : Std.HashMap BVBit Nat).insert { w := 1, var := 0, idx := 0 } 0
def isBVar : Expr → Bool | .bvar _ => true | _ => false
def found : List Bool := (reconstructCounterExample input #[] 0 {}).toList.map fun r => isBVar r.1
#eval found
theorem one {β : Type} (b : β) : (({} : Std.HashMap Nat β).insert 0 b).toList = [(0, b)] := by
  have := Std.HashMap.toList_insert_perm (m := ({} : Std.HashMap Nat β)) (k := 0) (v := b)
  simpa using this
theorem kept (p : BVBit → Nat → Bool) (h : p { w := 1, var := 0, idx := 0 } 0 = true) : (input.filter p).toList = [({ w := 1, var := 0, idx := 0 }, 0)] := by
  have h1 : input.toList = [({ w := 1, var := 0, idx := 0 }, 0)] := by
    have := Std.HashMap.toList_insert_perm (m := ({} : Std.HashMap BVBit Nat)) (k := { w := 1, var := 0, idx := 0 }) (v := 0)
    simpa [input] using this
  have := Std.HashMap.toList_filter (m := input) (f := p)
  simpa [h1, h] using this
theorem is : found = [false] := by
  unfold found reconstructCounterExample
  simp only [Id.run, ← Std.HashMap.toArray_toList]
  rw [kept _ (by simp; rfl)]
  simp [← Std.HashMap.toArray_toList, pure, bind]
  rw [one]
  exact ⟨default, ⟨_, rfl⟩, rfl⟩
theorem other : found ≠ [false] := by native_decide
theorem no : False := other is
#print axioms no
