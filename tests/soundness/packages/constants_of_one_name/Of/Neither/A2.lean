module
public def one : Nat := 2
public theorem one_isnt : one = 1 → False := by unfold one; intro h; exact absurd h (by decide)
