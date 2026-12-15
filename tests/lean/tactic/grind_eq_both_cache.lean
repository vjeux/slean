import Lean
/-!
spec 021 FR19: `modifyEnv` at and above `MetaM` clears `Meta.Cache`, as `MetaM`'s `MonadEnv`
instance does. grind's attribute handlers add their entries in `MetaM`: between the left- and
right-hand side of a `grind _=_` theorem, the left-hand side's entry clears the cache, so the
right-hand side recomputes what the reference recomputes, fresh names included. The port added
the entry through `CoreM`'s `modifyEnv`, which kept `Meta.Cache`: the right-hand side reused the
left-hand side's work and took 6 fewer fresh names, and Mathlib's `Ring.inverse_star`
(`Mathlib.Algebra.Star.Basic`) wrote a different `.olean.private`. This file counts the fresh
names `addEMatchAttr` takes for theorems with instance arguments, and those of a later step.
-/
open Lean Meta Grind

class MyStar (α : Type) where star : α → α
class MyInv (α : Type) where inv : α → α
class MyRing (α : Type) extends MyStar α, MyInv α, Add α

theorem inv_star {α : Type} [MyRing α] (a : α) :
    MyInv.inv (MyStar.star a) = MyStar.star (MyInv.inv a) := sorry

theorem add_inv {α : Type} [MyRing α] (a b : α) :
    MyInv.inv (a + b) = MyInv.inv b + MyInv.inv a := sorry

/-- The fresh names `addEMatchAttr` takes for `n` with modifier `k`, then those of the same
theorem's right-hand side built after it in the same run. -/
def freshNames (n : Name) (k : EMatchTheoremKind) : MetaM (Nat × Nat) := do
  let i0 := (← getNGen).idx
  grindExt.addEMatchAttr n .global k (← getGlobalSymbolPriorities)
  let i1 := (← getNGen).idx
  let _ ← mkEMatchEqTheorem n (useLhs := false)
  let i2 := (← getNGen).idx
  return (i1 - i0, i2 - i1)

#eval freshNames ``inv_star (.eqBoth false)
#eval freshNames ``add_inv (.eqBoth false)
#eval freshNames ``inv_star (.eqLhs false)
#eval freshNames ``add_inv (.eqRhs false)
