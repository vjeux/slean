-- A function exported under a name that slean's own program defines and stock Lean's does not (`lean_nat_lxor` is an
-- inline function of `lean.h` there) runs by its own definition, interpreted and compiled.
@[noinline, export lean_nat_lxor] def added (a b : Nat) : Nat := a + b + 2 ^ 64
@[noinline, export lean_nat_add] def scaled (a b : Nat) : Nat := a * b + 1
@[noinline, export lean_array_pop] def pushed (a : Array Nat) : Array Nat := a.push 9
@[noinline, export lean_nat_dec_eq] def differ (a b : Nat) : Bool := a != b

-- Reached by another name.
@[noinline, export lean_nat_land] def joined (a b : Nat) : Nat := a + b + 7
@[implemented_by joined] def viaImplementedBy (a b : Nat) : Nat := a + b + 7
@[noinline] def viaCsimp (a b : Nat) : Nat := b + a + 7
@[csimp] theorem viaCsimp_eq : @viaCsimp = @joined := by funext a b; simp [viaCsimp, joined, Nat.add_comm]
@[noinline] def apply (f : Nat → Nat → Nat) (a b : Nat) : Nat := f a b

def loop (k : Nat) : Nat := Id.run do
  let mut s := 0
  for i in [0:k] do s := (s + added i 3 + scaled i 5 + (differ i 7).toNat + viaImplementedBy i 2 + viaCsimp i 1 + apply joined i 4) % 1000003
  return s

theorem added_eq : added 2 3 = 2 ^ 64 + 5 := by native_decide
theorem scaled_eq : scaled 3 4 = 13 := by native_decide
theorem pushed_eq : pushed #[1, 2] = #[1, 2, 9] := by native_decide
theorem differ_eq : differ 2 3 = true := by native_decide
theorem others_eq : (viaImplementedBy 2 3, viaCsimp 2 3, apply joined 2 3) = (12, 12, 12) := by native_decide
theorem loop_eq : loop 20000 = 283557 := by native_decide
#print axioms added_eq
#print axioms scaled_eq
#print axioms pushed_eq
#print axioms differ_eq
#print axioms others_eq
#print axioms loop_eq
#eval (added 2 3, scaled 3 4, pushed #[1, 2], differ 2 3, loop 20000)
