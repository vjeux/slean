/-!
Instances rebuilt at their expected type (Lean/Meta/WrapInstance.lean): `inferInstanceAs` on a
type synonym, sub-instances reused or re-wrapped, data fields moved into auxiliary definitions,
proofs into auxiliary theorems, and the `Meta.wrapInstance` traces (spec 001 FR1/FR3,
spec 004 FR9).
-/

def MyNat := Nat

instance : Add MyNat := inferInstanceAs (Add Nat)
instance : Inhabited MyNat := inferInstanceAs (Inhabited Nat)
instance : LT MyNat := inferInstanceAs (LT Nat)
instance : DecidableEq MyNat := inferInstanceAs (DecidableEq Nat)

#print instAddMyNat
#print instInhabitedMyNat

def MyList (α : Type) := List α

instance : Append (MyList α) := inferInstanceAs (Append (List α))
instance : Monad Option := inferInstanceAs (Monad Option)

example : (3 : Nat) + (4 : Nat) = 7 := rfl
example (a b : MyNat) : a + b = (a + b : Nat) := rfl

set_option trace.Meta.wrapInstance true in
instance : Mul MyNat := inferInstanceAs (Mul Nat)

set_option trace.Meta.wrapInstance true in
instance : Ord MyNat := inferInstanceAs (Ord Nat)

structure Pt where
  x : Nat
  y : Nat
  deriving Repr, BEq, Hashable, DecidableEq, Ord, Inhabited

#eval (Pt.mk 1 2 == Pt.mk 1 2, compare (Pt.mk 1 2) (Pt.mk 1 3), (default : Pt))

def MyNat2 := Nat deriving Add, Mul, LT, DecidableEq

#eval (show MyNat2 from (2 : Nat)) + (show MyNat2 from (3 : Nat)) == (show MyNat2 from (5 : Nat))

class AddMul (α : Type) extends Add α, Mul α where
  zero : α
  zero_add : ∀ a : α, zero + a = a

instance : AddMul Nat := { zero := 0, zero_add := Nat.zero_add }

set_option trace.Meta.wrapInstance true in
instance : AddMul MyNat := inferInstanceAs (AddMul Nat)

#print instAddMulMyNat
