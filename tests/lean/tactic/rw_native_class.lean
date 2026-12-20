/-!
spec 027 FR21: rewrites whose motive's binder has a class type (an instance rewritten): the
native question runs the motive's dependence test with the binder as a local instance, as
`withLocalDecl` registers it, and prints what the reference prints.
-/

example (inst1 inst2 : Add Nat) (h : inst1 = inst2) (f : Add Nat → Nat) :
    f inst1 = f inst2 := by
  rw [h]

example (p : Prop) (d1 d2 : Decidable p) (h : d1 = d2) : @decide p d1 = @decide p d2 := by
  rw [h]

example (inst1 inst2 : Add Nat) (h : inst1 = inst2) (a b : Nat) :
    @HAdd.hAdd Nat Nat Nat (@instHAdd Nat inst1) a b =
      @HAdd.hAdd Nat Nat Nat (@instHAdd Nat inst2) a b := by
  rw [h]
