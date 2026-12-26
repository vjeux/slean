module
import Of.Hidden.Base
public def over : Nat := base + 1
public theorem over_eq : over = 4 := by unfold over base; rfl
public theorem over_pos : 0 < over := by have : base = 3 := rfl; unfold over; omega
