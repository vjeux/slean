import Lean
open Lean Meta

/-!
spec 023 FR106: a type class search that ends with an exception throws Lean's.

* Each search has a heartbeat budget of its own (`SynthInstance.main`'s `withCurrHeartbeats`), a
  search nested in another or in a unification too, and at a limit names its own goal: `failed to
  synthesize`, with the limit's own message, whether the search's loop, its unifier or its `whnf`
  met it. (It was an internal error inside a unification, or met by the unifier, and a search was
  held to what the whole elaboration had left.)
* A goal that is not a class, met below the search's own, is `type class instance expected` (it was
  an internal error).
* Lean's `try … catch _` catches these: they are no runtime exceptions.
-/

class Lp (α : Type u) where
  a : Nat
class Lq (α : Type u) where
  a : Nat
instance lpq [Lq (Array α)] : Lp α := ⟨0⟩
instance lqp [Lp (Array α)] : Lq α := ⟨0⟩

def lpNat : Expr := mkApp (mkConst ``Lp [.zero]) (mkConst ``Nat)

/- (Whether `maxHeartbeats` ends a search in its unifier or in its `whnf` goes by what was allocated before, which slean counts
otherwise, DIFFERENCES.md.) -/
def report (x : MetaM Unit) : MetaM Unit := do
  try x; IO.println "ok"
  catch e => IO.println ((← e.toMessageData.toString).replace "timeout at `isDefEq`" "timeout at `whnf`")

/-! ## Limits -/

-- `synthPending` in a unification: the search's error, naming `Lp Nat`.
#eval show MetaM Unit from do
  let inst ← mkFreshExprMVar (some lpNat) .synthetic
  report (discard <| isDefEq (mkApp2 (mkConst ``Lp.a [.zero]) (mkConst ``Nat) inst) (mkNatLit 3))

-- The elaboration's `maxHeartbeats`, met by the search's `whnf`, counted from the search's start.
set_option maxHeartbeats 1000 in
#eval show MetaM Unit from report (discard <| synthInstance lpNat)
set_option synthInstance.maxHeartbeats 0 in
set_option maxHeartbeats 1000 in
#eval show MetaM Unit from report (discard <| synthInstance lpNat)

/-! ## Not a class -/

class K (α : Type) where
set_option checkBinderAnnotations false in
instance kinst [h : Nat] : K Bool where
class KK (α : Type) where
set_option checkBinderAnnotations false in
instance kkinst (β : Type) [h : ∀ (_x : β), List β] : KK β where

#synth K Bool
#synth KK Nat

/-! ## Around the search -/

-- `simp`'s instance argument: the error passes out of it, past the congruence theorem's
-- `try … catch _` (`simp` then visits the term by default congruence, and meets it again).
theorem foo [Lp Nat] : (1 + 1 = 3) = True := sorry
def P (a b : Prop) : Prop := a ∧ b
@[congr] theorem P_congr {a b c d : Prop} (h : a = c) (h' : c → b = d) : P a b = P c d := sorry
example : P (1 + 1 = 3) True := by simp only [foo]

-- `isClass?` is `none` where its search throws.
def viaInst (α : Type) [Lp α] : Type := match Lp.a α with | 0 => Inhabited α | _ => α
#eval show MetaM Unit from do
  let inst ← mkFreshExprMVar (some lpNat) .synthetic
  IO.println s!"{← isClass? (mkApp2 (mkConst ``viaInst) (mkConst ``Nat) inst)}"
