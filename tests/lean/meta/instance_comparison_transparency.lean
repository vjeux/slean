/-! `simp +arith` and `grind` compare a term's instance with Lean's own (`isDefEqI`): at `instances`
transparency up to Lean v4.35.0, so an `implicit_reducible` instance is an unknown operation there,
and at `implicit` from v4.36.0 on. -/

@[implicit_reducible] def natAdd : HAdd Nat Nat Nat := instHAdd
@[instance_reducible] def natAdd' : HAdd Nat Nat Nat := instHAdd
@[implicit_reducible] def natLE : LE Nat := instLENat
@[implicit_reducible] def intAdd : HAdd Int Int Int := instHAdd

example (a b : Nat) : @HAdd.hAdd Nat Nat Nat natAdd a b = b + a := by simp +arith only
example (a b : Nat) : @HAdd.hAdd Nat Nat Nat natAdd' a b = b + a := by simp +arith only
example (a b : Nat) (h : a ≤ b) : @LE.le Nat natLE (a + 1) (b + 1) := by simp +arith only [h]
example (a b : Int) : @HAdd.hAdd Int Int Int intAdd a b = b + a := by simp +arith only
example (a b : Int) : @HAdd.hAdd Int Int Int intAdd a b = b + a := by grind
