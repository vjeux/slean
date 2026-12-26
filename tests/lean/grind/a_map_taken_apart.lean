import Lean
/-! spec 016 FR18: the root of a `grind` goal's `enodeMap` has a field more than Lean's type (slean keeps its store of the
goal there). A program that takes the map apart has that object's memory for the next one with one field, which then has a field
too many as well: a number in an `Option`, a text in a `Json`, a literal in a term that goes into the file. -/
open Lean Meta Grind Elab Term
abbrev Nodes := PersistentHashMap ExprPtr ENode
opaque x : Nat
opaque y : Nat
opaque f : Nat → Nat
def withNodes {α} (k : Nodes → MetaM α) : MetaM α := do
  let p ← mkFreshExprMVar (mkConst ``True)
  let goal ← GrindM.run (params := ← mkDefaultParams {}) do
    let goal ← mkGoalCore p.mvarId!
    GoalM.run' goal do
      internalize (mkConst ``x) 0
      internalize (mkApp (mkConst ``f) (mkConst ``y)) 1
  k (nodes goal)
where
  @[noinline] nodes (goal : Goal) : Nodes := goal.enodeMap
/-- How many slots the root has, in the memory of the root, by `f`. -/
@[specialize] def inPlace {α} (none : α) (f : Nat → α) (m : Nodes) : α := match m with
  | ⟨.entries slots⟩ => f slots.size
  | _ => none
@[noinline] def anOption : Nodes → Option Nat := inPlace none some
@[noinline] def anExcept : Nodes → Except String Nat := inPlace (.error "") .ok
@[noinline] def aText : Nodes → Format := inPlace .nil fun n => .text (toString n)
@[noinline] def aJson : Nodes → Json := inPlace .null fun n => .str (toString n)
@[noinline] def aNumber : Nodes → Literal := inPlace (.strVal "") .natVal
@[noinline] def aString : Nodes → Literal := inPlace (.natVal 0) fun n => .strVal (toString n)
@[noinline] def aValue : Nodes → DataValue := inPlace (.ofBool true) .ofNat
#eval withNodes fun m => return anOption m
#eval withNodes fun m => logInfo m!"{anOption m}"
#eval withNodes fun m => do IO.println (← IO.ofExcept (anExcept m))
#eval withNodes fun m => return (aText m).pretty
#eval withNodes fun m => return (aJson m).compress
-- (sorted: the order is that of addresses)
#eval withNodes fun m => return ((m.map (·.generation)).toList.map (·.2)).mergeSort
elab "a_number%" : term => withNodes fun m => return .lit (aNumber m)
elab "a_string%" : term => withNodes fun m => return .lit (aString m)
elab "with_a_value%" : term => withNodes fun m => return .mdata (({} : MData).insert `slots (aValue m)) (mkNatLit 7)
def number : Nat := a_number%
def string : String := a_string%
def value : Nat := with_a_value%
#eval (number, string, value)
#print number
theorem is_32 : a_number% = 32 := rfl
theorem sum : number + value = 39 := by simp [number, value]
#print axioms is_32
#print axioms sum
