import Lean
/-!
spec 016 FR12: a derived `Hashable` mixes in a constructor's proof fields too, each with hash 0:
`Rat` (two proofs) and the compiler's `Arg` and `LetValue`, whose constructors of one phase hold a
proof of it. The hashes of values of each, beside constructors without a proof and the
hand-written instances of `Fin` and subtypes.
-/
open Lean Compiler LCNF

#eval hash (0 : Rat)
#eval hash (1 / 2 : Rat)
#eval hash (-3 / 7 : Rat)
#eval hash (⟨3, by decide⟩ : { n : Nat // n < 5 })
#eval hash (3 : Fin 7)

#eval hash (.fvar ⟨`x⟩ : Arg .pure)
#eval hash (.erased : Arg .pure)
#eval hash (.type (.sort .zero) : Arg .pure)

def x : FVarId := ⟨`x⟩
def args : Array (Arg .pure) := #[.erased, .fvar x, .type (.const `Nat [])]
def info : CtorInfo := { name := `C, cidx := 1, size := 2, usize := 0, ssize := 0 }

#eval hash (.lit (.nat 3) : LetValue .pure)
#eval hash (.erased : LetValue .pure)
#eval hash (.proj ``Prod 0 x : LetValue .pure)
#eval hash (.const `f [.zero] args : LetValue .pure)
#eval hash (.fvar x args : LetValue .pure)
#eval hash (.ctor info #[.erased] : LetValue .impure)
#eval hash (.oproj 2 x : LetValue .impure)
#eval hash (.uproj 2 x : LetValue .impure)
#eval hash (.sproj 2 4 x : LetValue .impure)
#eval hash (.fap `f #[.erased] : LetValue .impure)
#eval hash (.pap `f #[.erased] : LetValue .impure)
#eval hash (.reset 2 x : LetValue .impure)
#eval hash (.reuse x info true #[.erased] : LetValue .impure)
#eval hash (.box (.const `UInt8 []) x : LetValue .impure)
#eval hash (.unbox x : LetValue .impure)
#eval hash (.isShared x : LetValue .impure)
