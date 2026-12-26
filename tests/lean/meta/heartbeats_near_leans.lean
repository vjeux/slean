import Lean
/-! spec 001 FR5: what the engine's questions count comes near to what they take in stock Lean, and stays under it. Each question
is asked twice: under a twentieth more than the allocations that stock Lean v4.36.0 makes for it (the number after its name), where
it's answered, and under a part of them, where it isn't. (Until Dec 26, 2026 that part was enough here for a search among many
instances: one that stock Lean gives up at its limit went on, and took what it found, or a minute more. A module of a library of
quantum topology was right in stock Lean only because such a search ends, and the one after it finds the instance.) `split` runs
`simp` without a set of theorems, for which Lean's `rewritePre` takes nothing. -/
open Lean Meta Elab Command Term

namespace Near

class Mul' (α : Type u) where mul : α → α → α
class One' (α : Type u) where one : α
class Add' (α : Type u) where add : α → α → α
class Zero' (α : Type u) where zero : α
class Neg' (α : Type u) where neg : α → α
class Semigroup' (α : Type u) extends Mul' α
class Monoid' (α : Type u) extends Semigroup' α, One' α
class CommMonoid' (α : Type u) extends Monoid' α
class AddMonoid' (α : Type u) extends Add' α, Zero' α
class AddCommMonoid' (α : Type u) extends AddMonoid' α
class AddCommGroup' (α : Type u) extends AddCommMonoid' α, Neg' α
class Semiring' (α : Type u) extends AddCommMonoid' α, Monoid' α
class CommSemiring' (α : Type u) extends Semiring' α, CommMonoid' α
class Ring' (α : Type u) extends Semiring' α, AddCommGroup' α
class CommRing' (α : Type u) extends Ring' α, CommMonoid' α
class Module' (R : Type u) (M : Type v) [Semiring' R] [AddCommMonoid' M] where smul : R → M → M

instance [CommRing' α] : CommSemiring' α where
instance : CommRing' Int where
  add := Int.add
  zero := 0
  mul := Int.mul
  one := 1
  neg := Int.neg
instance [Mul' α] [Mul' β] : Mul' (α × β) := ⟨fun a b => (Mul'.mul a.1 b.1, Mul'.mul a.2 b.2)⟩
instance [CommRing' α] [CommRing' β] : CommRing' (α × β) where
  add a b := (Add'.add a.1 b.1, Add'.add a.2 b.2)
  zero := (Zero'.zero, Zero'.zero)
  mul := Mul'.mul
  one := (One'.one, One'.one)
  neg a := (Neg'.neg a.1, Neg'.neg a.2)
instance {ι : Type u} {α : Type v} [CommRing' α] : CommRing' (ι → α) where
  add a b i := Add'.add (a i) (b i)
  zero _ := Zero'.zero
  mul a b i := Mul'.mul (a i) (b i)
  one _ := One'.one
  neg a i := Neg'.neg (a i)
instance [Semiring' R] : Module' R R := ⟨Mul'.mul⟩
instance [Semiring' R] [AddCommMonoid' M] [Module' R M] [AddCommMonoid' N] [Module' R N] [AddCommMonoid' (M × N)] :
    Module' R (M × N) := ⟨fun r x => (Module'.smul r x.1, Module'.smul r x.2)⟩

/-! `Shape` has 41 instances for a triple, each with three universes, as `Category` has hundreds. Only the first of them fits, and
is tried last. -/
class Shape (α : Type u) where shape : Nat
class Never (n : Nat) (α : Type u) where
@[reducible] def never.{u, v, w} (n : Nat) {α : Type u} {β : Type v} {γ : Type w} [Never n α] : Shape (α × β × γ) := ⟨n⟩
instance {α : Type u} {β : Type v} {γ : Type w} : Shape (α × β × γ) := ⟨3⟩
set_option warn.classDefReducibility false in
run_cmd for i in [0:40] do
  let n := mkIdent (.mkSimple s!"never{i}")
  elabCommand (← `(@[instance, instance_reducible] def $n := @never $(quote i)))

def twice (f : Nat → Nat) (n : Nat) : Nat := f (f n)

/-- What `x` gives when `limit` allocations may be made in it. (A search says in its own words that it came to the limit.) -/
def under (limit : Nat) (x : MetaM Bool) : MetaM String := do
  let start ← IO.getNumHeartbeats
  tryCatchRuntimeEx
    (withTheReader Core.Context (fun c => { c with initHeartbeats := start, maxHeartbeats := limit }) do
      return if ← x then "yes" else "no")
    fun ex => do
      let said := (← ex.toMessageData.toString).splitOn "heartbeats"
      return if ex.isMaxHeartbeat || said.length > 1 then "timeout" else "error"

/-- Asks `q`, whose caches are empty, under both limits. -/
def ask (name : String) (count less : Nat) (q : MetaM Bool) : MetaM Unit := do
  let q : MetaM Bool := withoutModifyingState do
    modifyThe Meta.State fun s => { s with cache := {} }
    q
  IO.println s!"{name}: {← under (count + count / 20) q}, {← under less q}"

/-- An instance of the type: the search's own limit is the elaboration's here. -/
elab "#find " name:str count:num less:num t:term : command => liftTermElabM do
  let e ← instantiateMVars (← elabType t)
  withOptions (·.set `synthInstance.maxHeartbeats 0) <|
    ask name.getString count.getNat less.getNat (return (← synthInstance? e).isSome)

elab "#equal " name:str count:num less:num t:term : command => liftTermElabM do
  let e ← instantiateMVars (← elabTermAndSynthesize t none)
  lambdaTelescope e fun _ b => do
    let some (_, l, r) := b.eq? | throwError "not an equation: {b}"
    ask name.getString count.getNat less.getNat (isDefEq l r)

set_option maxHeartbeats 0

#find "an instance of a product" 4217 2000 CommRing' ((Int × Int) × (Int × Int) × Int)
#find "a smaller class of a function type" 8227 4000 Mul' (Nat → (Int × Int) × (Nat → Int))
#find "a module over a product" 19330 9000 Module' (Int × Int) ((Int × Int) × (Int × Int) × (Int × Int))
#find "a module over a function type" 8120 3500 Module' (Nat → Int) ((Nat → Int) × (Nat → Int))
#find "no instance, found late" 4357 2000 CommRing' (Int × (Int × (Int × (Int × Nat))))
#find "one of many instances" 35074 20000 Shape (Nat × Int × Bool)
#equal "definitions unfolded" 1960 1000 fun n =>
  twice (twice (twice Nat.succ)) n = Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ n)))))))

/-- `[0, …, n - 1]` -/
def numbers (n : Nat) : MetaM Expr := mkListLit (mkConst ``Nat) ((List.range n).map (toExpr ·))
/-- `p ∧ (p ∧ …)` -/
def ands (n : Nat) (p : Expr) : Expr := n.fold (fun _ _ e => mkApp2 (mkConst ``And) p e) p

run_meta withLocalDeclD `p (mkSort .zero) fun p => do
  let list ← mkEq (← numbers 100) (← numbers 100)
  let ands := ands 100 p
  let ctx ← Simp.mkContext (config := Simp.neutralConfig) (simpTheorems := #[{}]) (congrTheorems := {})
  let simp (e : Expr) : MetaM Bool := do
    discard <| Simp.main e ctx (methods := Simp.mkDefaultMethodsCore #[])
    return true
  let split (e : Expr) : MetaM Bool := do discard <| Split.simpMatch e; return true
  ask "split, a list of numbers" 10111 6500 (split list)
  ask "split, a conjunction" 4910 3000 (split ands)
  ask "simp, a list of numbers" 20332 9000 (simp list)
  ask "simp, a conjunction" 9153 4000 (simp ands)

end Near
