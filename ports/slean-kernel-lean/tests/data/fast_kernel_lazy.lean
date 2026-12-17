-- A check loads the constants it needs when it first needs one, not the constants their values
-- name (spec 014 FR15): `Nat.gcd`'s value reaches well-founded recursion, which this check never
-- needs.
theorem fkLazy : Nat.gcd 4 6 = Nat.gcd 4 6 := rfl
