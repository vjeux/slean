import Lean

/-!
spec 027 FR13: an `isExprDefEqAux` answer recorded for two terms with free variables must not be
replayed once the metavariable assignments it depended on have changed. Here the problem's
let-variable `y` has a synthetic opaque metavariable `?m` as its value: `walk 300 x =?= walk 300 y`
fails while `?m` is unassigned, and must succeed once `?m := x`, although the terms and the
declarations they reach are the same objects. The structure instance below is the shape of
Mathlib's `CommGroup.toCancelCommMonoid` (`{ ‹CommGroup G›, Group.toCancelMonoid with }`), whose
`let __src := ‹CommGroup G›` source is such a let-variable until the `‹›` tactic block runs.
-/

def walk : Nat → Nat → Nat
  | 0, x => x
  | n + 1, x => walk n x

set_option maxHeartbeats 0

open Lean Meta in
#eval show MetaM Unit from do
  withLocalDeclD `x (mkConst ``Nat) fun x => do
    let m ← mkFreshExprMVar (mkConst ``Nat) (kind := .syntheticOpaque)
    withLetDecl `y (mkConst ``Nat) m fun y => do
      let t := mkApp2 (mkConst ``walk) (mkNatLit 300) x
      let s := mkApp2 (mkConst ``walk) (mkNatLit 300) y
      for _ in [0:5] do
        logInfo m!"before: {← isDefEq t s}"
      m.mvarId!.assign x
      for _ in [0:5] do
        logInfo m!"after: {← isDefEq t s}"

universe u

class Monoid' (M : Type u) extends Mul M, One M where
  mul_one : ∀ a : M, a * 1 = a

class CommMonoid' (M : Type u) extends Monoid' M where
  mul_comm : ∀ a b : M, a * b = b * a

class CancelMonoid' (M : Type u) extends Monoid' M where
  cancel : ∀ a b c : M, a * b = a * c → b = c

class CancelCommMonoid' (M : Type u) extends CancelMonoid' M, CommMonoid' M

class Group' (G : Type u) extends Monoid' G, Inv G where
  inv_mul : ∀ a : G, a⁻¹ * a = 1

class CommGroup' (G : Type u) extends Group' G, CommMonoid' G

axiom cancelAx {G : Type u} [Group' G] (a b c : G) : a * b = a * c → b = c

variable {G : Type u}

instance (priority := 100) Group'.toCancelMonoid' [Group' G] : CancelMonoid' G :=
  { cancel := cancelAx }

section
variable [CommGroup' G]

instance (priority := 100) CommGroup'.toCancelCommMonoid' : CancelCommMonoid' G :=
  { ‹CommGroup' G›, Group'.toCancelMonoid' with }
end

#print axioms CommGroup'.toCancelCommMonoid'
