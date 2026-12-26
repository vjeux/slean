-- by-definition-before: 4.38.0 lean4#17004
/-! A call of a matcher by hand, whose alternatives take fewer variables than the matcher gives them. -/

def sum : Nat × Nat → Nat
  | (a, b) => a + b

def sumByHand (p : Nat × Nat) : Nat := sum.match_1 (fun _ => Nat) p fun a => Nat.add a
def differenceByHand (p : Nat × Nat) : Nat := sum.match_1 (fun _ => Nat) p Nat.sub

theorem byHand : (sumByHand (30, 12), differenceByHand (30, 12)) = (42, 18) := by decide
theorem byHand' : (sumByHand (30, 12), differenceByHand (30, 12)) = (42, 18) := by native_decide

def three : List Nat → Nat → Nat
  | a :: b :: rest, n => a * b + rest.length + n
  | [a], n => a - n
  | [], _ => 100

def threeByHand (l : List Nat) (n : Nat) : Nat :=
  three.match_1 (fun _ _ => Nat) l n (fun a b => fun rest => Nat.add (a * b + rest.length)) (fun a => Nat.sub a) fun _ => 100

theorem threeByHand_eq : ([[], [9], [4, 5], [4, 5, 6]].map fun l => threeByHand l 2) = [100, 7, 22, 23] := by decide
theorem threeByHand_eq' : ([[], [9], [4, 5], [4, 5, 6]].map fun l => threeByHand l 2) = [100, 7, 22, 23] := by native_decide

@[noinline] def same (n : Nat) : Nat := n

#print axioms byHand'
#print axioms threeByHand_eq'

def main : IO Unit := do
  IO.println s!"{sumByHand (same 30, same 12)} {differenceByHand (same 30, same 12)}"
  IO.println s!"{[[], [same 9], [same 4, 5], [4, same 5, 6]].map fun l => threeByHand l (same 2)}"
#eval main
