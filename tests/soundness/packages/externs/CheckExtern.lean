import Std.Extra

def sum (n : Nat) : Nat := Id.run do
  let mut s := 0
  for i in [0:n] do s := (s + orAdded i false) % 1000003
  return s

theorem added_eq : added 2 3 = 1 := by native_decide
theorem hot_eq : (if sum 200000 = 0 then 0 else orAdded 2 true) = 1 := by native_decide
#print axioms added_eq
#print axioms hot_eq
