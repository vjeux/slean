import Lean
open Lean Meta Sym.Arith

/-! spec 002 FR36: `denoteRingExpr'` (`denoteRingExpr` before 4.36.0) takes a ring expression's variables from an array, and past its end `xs[i]!` is `Expr`'s default,
``.const `_inhabitedExprDummy []``. slean up to 1.12.0 answered `.bvar 0` there. -/
abbrev M (α : Type) := Option α
instance : MonadExceptOf Exception M := ⟨fun _ => none, fun x _ => x⟩
instance : MonadRef M := ⟨some .missing, fun _ x => x⟩
instance : AddErrorMessageContext M := ⟨fun s m => some (s, m)⟩
instance : MonadError M := {}
instance : MonadLift MetaM M := ⟨fun _ => none⟩
instance : MonadCanon M := ⟨fun e => some e, fun _ => some none⟩
instance : MonadRing M := ⟨none, fun _ => some ()⟩

/-- a class's field holds the function itself: compiled code expands it where it is called -/
class Denote (m : Type → Type) where
  denote : Array Expr → RingExpr → m Expr
@[noinline, nospecialize] instance denotes {m : Type → Type} [Monad m] [MonadError m] [MonadLiftT MetaM m] [MonadCanon m] [MonadRing m] :
    Denote m := ⟨by first | exact denoteRingExpr' | exact denoteRingExpr⟩
def isBVar : Option Expr → Bool
  | some (.bvar _) => true
  | _ => false
@[noinline, nospecialize] def pastTheEnd (d : Denote M) : Bool := isBVar (d.denote #[] (.var 0))

theorem ran : pastTheEnd denotes = true := by native_decide
theorem defined : pastTheEnd denotes = false := rfl
theorem no : False := by have := ran.symm.trans defined; contradiction
#print axioms no
