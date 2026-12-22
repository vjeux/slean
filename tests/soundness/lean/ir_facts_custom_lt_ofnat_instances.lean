-- slean-ir facts: custom LT Nat / LE Nat / OfNat Nat instances must never forge native range bounds
set_option warn.classDefReducibility false in
def revLT : LT Nat := ⟨fun a b => b < a⟩

def spinRevLT (x : { x : Nat // @LT.lt Nat revLT x 10 }) : Nat → Nat → Nat
  | 0, acc => acc
  | k + 1, acc => spinRevLT x k (acc + (10 - x.val))

def bigX : { x : Nat // @LT.lt Nat revLT x 10 } := ⟨100, show 10 < 100 from by decide⟩
theorem bad_revlt : spinRevLT bigX 5000 0 ≠ 0 := by native_decide

set_option warn.classDefReducibility false in
def badOfNat : OfNat Nat 10 := ⟨100⟩

def spinBadOfNat (x : Fin (@OfNat.ofNat Nat 10 badOfNat)) : Nat → Nat → Nat
  | 0, acc => acc
  | k + 1, acc => spinBadOfNat x k (acc + (10 - x.val))

def bigFin : Fin (@OfNat.ofNat Nat 10 badOfNat) := ⟨50, show 50 < 100 from by decide⟩
theorem bad_ofnat : spinBadOfNat bigFin 5000 0 ≠ 0 := by native_decide
#print axioms bad_revlt
#print axioms bad_ofnat
