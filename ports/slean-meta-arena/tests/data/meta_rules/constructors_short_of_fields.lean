import Lean

/-!
From v4.37.0 on, `isDefEqEtaStruct` (src/Lean/Meta/ExprDefEq.lean) also compares a structure's constructor that is short
of arguments: it applies both sides to variables for the missing ones (GitHub #22). Before, it gave up.
-/

open Lean Meta Elab Command Term

structure T where
  val : Bool
  proof : True
structure Pair (α : Type) where
  fst : α
  snd : True
structure Box where
  val : Bool
structure Three where
  a : Nat
  b : True
  c : True

axiom x : True → T
axiom p : True → Pair Nat
axiom b : Bool → Box
axiom t : True → True → Three
axiom u : True → Three

/-- Whether `a` and `b` are definitionally equal at `reducible` and at `default` transparency. -/
def ask (what : String) (a b : TermElabM Expr) : CommandElabM Unit := liftTermElabM do
  let a ← instantiateMVars (← a)
  let b ← instantiateMVars (← b)
  let answer (tr : TransparencyMode) (a b : Expr) : MetaM Bool :=
    withoutModifyingState <| withTransparency tr <| isDefEq a b
  IO.println s!"{what}: {← answer .reducible a b}, {← answer .default a b}; the other way {
    ← answer .reducible b a}, {← answer .default b a}"

#eval ask "one field missing" (do elabTerm (← `(T.mk (x True.intro).val)) none) (do elabTerm (← `(x)) none)
#eval ask "one field missing, with a parameter"
  (do elabTerm (← `(Pair.mk (p True.intro).fst)) none) (do elabTerm (← `(p)) none)
#eval ask "every field missing" (do elabTerm (← `(Box.mk)) none) (do elabTerm (← `(b)) none)
#eval ask "two fields missing"
  (do elabTerm (← `(Three.mk (t True.intro True.intro).a)) none) (do elabTerm (← `(t)) none)
#eval ask "the last field missing"
  (do elabTerm (← `(Three.mk (u True.intro).a True.intro)) none) (do elabTerm (← `(u)) none)
#eval ask "none missing"
  (do elabTerm (← `(T.mk (x True.intro).val True.intro)) none) (do elabTerm (← `(x True.intro)) none)
#eval ask "another value" (do elabTerm (← `(T.mk true)) none) (do elabTerm (← `(x)) none)
