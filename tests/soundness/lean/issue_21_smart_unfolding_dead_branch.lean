-- min-lean: 4.37.0
-- #21: v4.37 smart unfolding must handle dead && branch cleanly
def f21 (x : Nat) : Bool := false && (x == 0)
theorem t21 (x : Nat) : f21 x = false := rfl
