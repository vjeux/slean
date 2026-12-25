-- by-definition-before: 4.38.0 lean4#16939
/-!
`withPtrEq a b k h` is `k ()`, and what's compiled for it may go without `k` where `a` and `b` are one object. Two functions can be one
object and not equal: of a proposition that a function was given, its object has nothing. (Lean 4.38 refuses the first.)
-/

def at' (P : Prop) : (Prop → Bool) → Bool := fun g => g P

theorem at'_ne : at' True ≠ at' False := by
  intro h
  classical
  have := congrFun h fun P => decide P
  simp [at'] at this

def equal : Bool := withPtrEq (at' True) (at' False) (fun _ => false) fun h => absurd h at'_ne
theorem equal_eq : equal = false := rfl
theorem equal_eq' : equal = false := by native_decide

/-- A function in a field, below a list. -/
structure Holds where
  n : Nat
  f : (Prop → Bool) → Bool

theorem holds_ne : [Holds.mk 1 (at' True)] ≠ [Holds.mk 1 (at' False)] := by
  intro h
  injection h with h
  injection h with _ h
  exact at'_ne h

def equalBelow : Bool := withPtrEq [Holds.mk 1 (at' True)] [Holds.mk 1 (at' False)] (fun _ => false) fun h => absurd h holds_ne
theorem equalBelow_eq : equalBelow = false := rfl

/-- Values without functions are still compared by their object first. -/
def tree : Nat → List (Nat × String) := fun n => (List.range n).map fun i => (i, "x")

def equalTrees (a b : List (Nat × String)) : Bool :=
  withPtrEq a b (fun _ => dbgTrace "compared" fun _ => decide (a = b)) (by simp [dbgTrace])

#print axioms equal_eq'

def main : IO Unit := do
  IO.println s!"{equal} {equalBelow}"
  let t := tree 3
  IO.println s!"{equalTrees t t}"
#eval main
