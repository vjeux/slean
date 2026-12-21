-- #16 / D3: unused argument holding refused Nat.pow must still be refused deterministically
def ignoreY (x _y : Nat) : Nat := x
theorem badIgnore : ignoreY 0 (2 ^ 4294967296) = ignoreY 0 1 := rfl
#print axioms badIgnore
