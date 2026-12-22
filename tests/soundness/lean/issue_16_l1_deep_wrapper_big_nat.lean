-- L1 / D3: unused argument holding refused Nat.pow behind >3 wrappers must still be refused
def wrapId (x : Nat) : Nat := x
def ignoreY2 (x _y : Nat) : Nat := x
theorem badIgnoreDeep :
    ignoreY2 0 (wrapId (wrapId (wrapId (wrapId (wrapId (2 ^ 4294967296)))))) = ignoreY2 0 1 :=
  rfl
#print axioms badIgnoreDeep
