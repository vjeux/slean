module
public import Of.Hidden.Over
/-- This module's own, of the same name as one that it doesn't see: nothing here needs the two to be one. -/
@[expose] public def base : Nat := 7
public theorem uses : over = 4 := over_eq
public theorem positive : 0 < over := over_pos
public theorem mine : base = 7 := rfl
