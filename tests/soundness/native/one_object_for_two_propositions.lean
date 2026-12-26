-- by-definition-before: 4.36.0 lean4#15252 (from then on Lean refuses the file)
/-!
`withPtrEq a b k h` is `k ()`, and what's compiled for it may go without `k` where `a` and `b` are one object. All propositions are one
object in compiled code, and so are all types.
-/

theorem unequal : True ≠ False := by simp

def direct : Bool := withPtrEq True False (fun _ => false) fun h => absurd h unequal
theorem direct_eq : direct = false := rfl
theorem direct_eq' : direct = false := by native_decide

def asDecidable : Bool := @decide _ (withPtrEqDecEq True False fun _ => isFalse unequal)
theorem asDecidable_eq : asDecidable = false := by native_decide

def anyType {α : Type u} (a b : α) (k : Unit → Bool) (h : a = b → k () = true) : Bool := withPtrEq a b k h
def asFunction : (a b : Prop) → (k : Unit → Bool) → (a = b → k () = true) → Bool := withPtrEq
def fromElsewhere : List Bool :=
  [anyType True False (fun _ => false) fun h => absurd h unequal, asFunction True False (fun _ => false) fun h => absurd h unequal]
theorem fromElsewhere_eq : fromElsewhere = [false, false] := by native_decide

/-- In a list, and in a structure. -/
structure Statement where
  name : String
  holds : Prop

def inside : List Bool := [
  withPtrEq [True] [False] (fun _ => false) fun h => by simp at h,
  withPtrEq (some (Statement.mk "a" True)) (some (Statement.mk "a" False)) (fun _ => false) fun h => by simp at h]
theorem inside_eq : inside = [false, false] := by native_decide

/-- Numbers and strings are compared as before. -/
def numbers (a b : List (Nat × String)) : Bool × Bool :=
  (withPtrEq a b (fun _ => decide (a = b)) (by simp), @decide _ (withPtrEqDecEq a b fun _ => inferInstance))

@[noinline] def same (n : Nat) : Nat := n

#print axioms direct_eq'
#print axioms asDecidable_eq
#print axioms fromElsewhere_eq
#print axioms inside_eq

def main : IO Unit := do
  IO.println s!"{direct} {asDecidable} {fromElsewhere} {inside}"
  let l := [(same 1, "x")]
  IO.println s!"{numbers l l} {numbers l [(1, "x")]} {numbers l [(2, "x")]}"
#eval main
