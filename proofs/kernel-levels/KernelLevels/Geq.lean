import KernelLevels.Size
import KernelLevels.Canonical

/-! `is_equivalent` and `is_geq` of Lean's kernel, the last of the steps in `level.rs`: `is_geq_core` ends, since each call inside it has smaller
levels (`Size.lean`). -/

namespace KernelLevels

theorem size_parts (a b : Level) : size a < size (.max a b) ∧ size b < size (.max a b) ∧ size a < size (.imax a b) ∧
    size b < size (.imax a b) := by
  have := size_le a; have := size_le b
  simp only [size, nodes, isSucc] at *
  simp; omega

theorem size_base {l : Level} (h : (toOffset l).2 > 0) : size (toOffset l).1 < size l := by
  have h1 := isSucc_of_offset h
  have h2 := isSucc_toOffset l 0
  simp only [size, nodes_toOffset, h1, h2]; simp

/-- The sides of a `max`. -/
def maxOf : Level → Option (Level × Level)
  | .max a b => some (a, b)
  | _ => none

/-- The sides of an `imax`. -/
def imaxOf : Level → Option (Level × Level)
  | .imax a b => some (a, b)
  | _ => none

theorem eq_of_maxOf {l a b : Level} (h : maxOf l = some (a, b)) : l = .max a b := by cases l <;> simp_all [maxOf]
theorem eq_of_imaxOf {l a b : Level} (h : imaxOf l = some (a, b)) : l = .imax a b := by cases l <;> simp_all [imaxOf]

theorem size_normalize (l : Level) : size (normalize l) ≤ size l := (normalize_le l).2

theorem size_maxOf {l a b : Level} (h : maxOf l = some (a, b)) : size (normalize a) < size l ∧ size (normalize b) < size l := by
  rw [eq_of_maxOf h]
  have := size_parts a b; have := size_normalize a; have := size_normalize b; omega

theorem size_imaxOf {l a b : Level} (h : imaxOf l = some (a, b)) : size (normalize a) < size l ∧ size (normalize b) < size l := by
  rw [eq_of_imaxOf h]
  have := size_parts a b; have := size_normalize a; have := size_normalize b; omega

theorem size_bases {a b : Level} (h : (toOffset a).2 = (toOffset b).2 ∧ (toOffset a).2 > 0) :
    size (normalize (toOffset a).1) + size (normalize (toOffset b).1) < size a + size b := by
  have := size_normalize (toOffset a).1; have := size_normalize (toOffset b).1
  have := size_base (l := a) (by omega); have := size_base (l := b) (by omega); omega

/-- `level_geq_core`; `level_geq_part a b` is this of `normalize a` and `normalize b`. -/
def levelGeqCore (l1 l2 : Level) : Bool :=
  if l1 == l2 || l2 == .zero then true
  else match _h : maxOf l2 with
  | some (a, b) => levelGeqCore (normalize l1) (normalize a) && levelGeqCore (normalize l1) (normalize b)
  | none =>
  if (match _h : maxOf l1 with
    | some (a, b) => levelGeqCore (normalize a) (normalize l2) || levelGeqCore (normalize b) (normalize l2)
    | none => false) then true
  else match _h : imaxOf l2 with
  | some (a, b) => levelGeqCore (normalize l1) (normalize a) && levelGeqCore (normalize l1) (normalize b)
  | none =>
  match _h : imaxOf l1 with
  | some (_, b) => levelGeqCore (normalize b) (normalize l2)
  | none =>
  if (toOffset l1).1 == (toOffset l2).1 || (toOffset l2).1 == .zero then (toOffset l1).2 ≥ (toOffset l2).2
  else if _h : (toOffset l1).2 = (toOffset l2).2 ∧ (toOffset l1).2 > 0 then
    levelGeqCore (normalize (toOffset l1).1) (normalize (toOffset l2).1)
  else false
termination_by size l1 + size l2
decreasing_by
  · exact Nat.add_lt_add_of_le_of_lt (size_normalize l1) (size_maxOf _h).1
  · exact Nat.add_lt_add_of_le_of_lt (size_normalize l1) (size_maxOf _h).2
  · exact Nat.add_lt_add_of_lt_of_le (size_maxOf _h).1 (size_normalize l2)
  · exact Nat.add_lt_add_of_lt_of_le (size_maxOf _h).2 (size_normalize l2)
  · exact Nat.add_lt_add_of_le_of_lt (size_normalize l1) (size_imaxOf _h).1
  · exact Nat.add_lt_add_of_le_of_lt (size_normalize l1) (size_imaxOf _h).2
  · exact Nat.add_lt_add_of_lt_of_le (size_imaxOf _h).2 (size_normalize l2)
  · exact size_bases _h

/-- `level_geq` -/
def levelGeq (a b : Level) : Bool := levelGeqCore (normalize a) (normalize b) || atMost (form (normalize b)) (form (normalize a))

/-- `level_equiv` -/
def levelEquiv (a b : Level) : Bool := a == b || (normalize a == normalize b || same (form (normalize a)) (form (normalize b)))

end KernelLevels
