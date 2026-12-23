-- An `@[extern]` declaration of the file itself has no native code: evaluating it is an error, also in a function
-- that ran often before, and so was compiled.
@[extern "lean_nat_lxor"] def added (a b : @& Nat) : Nat := a + b + 2 ^ 64
@[extern "lean_nat_gcd"] def times (a b : @& Nat) : Nat := a * b
@[extern "lean_uint16_to_nat"] def low (x : UInt32) : Nat := x.toNat % 65536

@[noinline] def pick (n : Nat) (which : Nat) : Nat :=
  if which = 1 then added n 3 else if which = 2 then times n 12 else if which = 3 then low n.toUInt32 else n
def sum (n : Nat) : Nat := Id.run do
  let mut s := 0
  for i in [0:n] do s := (s + pick i 0) % 1000003
  return s

#eval sum 200000
#eval pick 2 1
#eval pick 8 2
#eval pick 70000 3
theorem sum_eq : sum 200000 = 840003 := by native_decide
theorem added_eq : (if sum 200000 = 0 then 0 else pick 2 1) = 1 := by native_decide
theorem times_eq : (if sum 200000 = 0 then 0 else pick 8 2) = 4 := by native_decide
theorem low_eq : (if sum 200000 = 0 then 0 else pick 70000 3) = 70000 := by native_decide
#print axioms sum_eq
#print axioms added_eq
#print axioms times_eq
#print axioms low_eq
