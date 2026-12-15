import Lean

/-! WrapInstance's and Coe's recordExtraModUseFromDecl, now slean-env's port called from
slean-meta, against Lean: instances wrapped through `inferInstanceAs` and `deriving` on a
definition (wrapInstance), and coercions expanded at elaboration (Coe's unfolding), with the
results checked. -/

def MyNat := Nat
instance : Add MyNat := inferInstanceAs (Add Nat)
instance : OfNat MyNat n := inferInstanceAs (OfNat Nat n)
def MyList := List Nat deriving Inhabited, BEq

#eval (show Nat from ((2 : MyNat) + (3 : MyNat)))
#eval (default : MyList) == ([] : List Nat)

structure Wrap where
  n : Nat
instance : Coe Wrap Nat := ⟨Wrap.n⟩
def w : Wrap := ⟨5⟩
#eval (w : Nat) + 1
#check fun (x : Wrap) => (x : Nat)
