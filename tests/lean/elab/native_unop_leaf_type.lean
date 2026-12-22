/-! spec 027 FR28: a native `unop%` (`-x`) elaborates as `Op.elabOp` does: the operand first,
without the expected type, then `mkUnOp f leaf` with no expected type, so `Neg.neg`'s type argument
is the operand's type (`T Int`), not the expected type (`T' Int`), and only then
`ensureHasType`. Mathlib's `HomotopyCofiber` hit it as universes in another order: `-𝟙 F` in
`biprod.lift (𝟙 F) (-𝟙 F)` took `biprod.lift`'s `F ⟶ F`. -/
abbrev T (α : Type) := α
abbrev T' (α : Type) := α
instance instNegT : Neg (T Int) := ⟨fun x => x⟩
def a : T Int := (1 : Int)
set_option pp.explicit true
def b (x : T Int) : T' Int := -x
#print b
def c (f : T' Int → Nat) (x : T Int) : Nat := f (-x)
#print c
def d (f : T' Int → Nat) : Nat := f (-a)
#print d
