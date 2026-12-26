module
public import Of.Hidden.Uses
/-! `Of.Hidden.Uses` is built before this is asked, so what it needs is right; and the same again, here. -/
public theorem uses_again : over = 4 := over_eq
public theorem positive_again : 0 < over := over_pos
public theorem mine_again : base = 7 := mine
#print axioms uses_again
#print axioms positive_again
#print axioms mine_again
#print axioms uses
