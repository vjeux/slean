module
public import Lib.M

@[noinline] public def helper (n : Nat) : Nat := n + 100
public theorem own : helper 5 = 105 := by native_decide
public theorem librarys : answer 5 = 6 := by native_decide
#print axioms own
#print axioms librarys
