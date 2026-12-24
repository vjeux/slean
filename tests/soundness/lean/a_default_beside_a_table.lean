-- min-lean: 4.36.0 (`reconstructCounterExample` takes a list of assignments before)
module
import all Lean.Meta.Tactic.BVDecide.Counterexample
import all Std.Sat.AIG.Basic
import Lean
open Lean Meta Std.Tactic.BVDecide Tactic.BVDecide Std.Sat

/-! spec 002 FR36: `reconstructCounterExample` looks for a variable's expression in a table with `get!`: without one it goes on with
`Expr`'s default, ``.const `_inhabitedExprDummy []``. slean up to 1.12.0 went on with `.bvar 0`. -/

/-- A circuit of one input, bit 0 of variable 0; no table names an expression for that variable. -/
def input : AIG BVBit where
  decls := #[.false, .atom { w := 1, var := 0, idx := 0 }]
  cache := ⟨({} : Std.HashMap _ _).insert (.atom { w := 1, var := 0, idx := 0 }) 1, ⟨by
      intro d i h
      simp only [Std.HashMap.getElem?_insert] at h
      split at h
      · next hd => simp at h hd; subst h; exact ⟨by decide, by simp [← hd]⟩
      · simp at h, by
      intro i h a ha
      match i, h with
      | 0, _ => simp at ha
      | 1, _ => simp at ha; subst ha; simp⟩⟩
  hdag := by intro i lhs rhs h hd; match i, h with | 0, _ => simp at hd | 1, _ => simp at hd
  hzero := by decide
  hconst := rfl
def isBVar : Expr → Bool | .bvar _ => true | _ => false
def found : List Bool := (reconstructCounterExample input #[] {}).toList.map fun r => isBVar r.1
#eval found
theorem one {β : Type} (b : β) : (({} : Std.HashMap Nat β).insert 0 b).toList = [(0, b)] := by
  have := Std.HashMap.toList_insert_perm (m := ({} : Std.HashMap Nat β)) (k := 0) (v := b)
  simpa using this
theorem is : found = [false] := by
  unfold found reconstructCounterExample
  simp [input, Array.zipIdx, Std.HashMap.forIn_eq_forIn_toList, one, Id.run, pure, bind]
  rfl
theorem other : found ≠ [false] := by native_decide
theorem no : False := other is
#print axioms no
