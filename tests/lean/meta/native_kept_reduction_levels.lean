import Lean

/-!
spec 027 FR20: what a question keeps of a reduction holds only while the metavariables it read are
what they were. `T h` is stuck on `h : Q ?v = Q ?w` until `?v := ?w`, then it is `PUnit`, whose
elements are equal; the comparison that assigns `?v` comes after two elements were first compared.
Every example elaborates and the output is reference Lean's.
-/

open Lean Meta

set_option linter.unusedVariables false

axiom Q.{u} (α : Type u) : Type
axiom PairT : Type → (β : Type) → β → Prop
def lhs {α β : Type} (_ : α = β) : Type := α
def rhs {α β : Type} (_ : α = β) : Type := β
def T {α β : Type} (h : α = β) : Type := @Eq.rec Type α (fun _ _ => Type) PUnit β h
def g (β : Type) (_ m : β) (α : Type) : Prop := PairT α β m

-- In a tactic block, and as a term.
example := fun (h : Q PUnit = Q PUnit) =>
  (by intro x y z w; rfl : ∀ x y z w : T h, g _ x z (lhs h) = g _ y w (rhs h))
example := fun (h : Q PUnit = Q PUnit) =>
  (fun x y z w => rfl : ∀ x y z w : T h, g _ x z (lhs h) = g _ y w (rhs h))

run_meta do
  let v ← mkFreshLevelMVar
  let w ← mkFreshLevelMVar
  let q (u : Level) := mkApp (mkConst ``Q [u]) (mkConst ``PUnit [mkLevelSucc u])
  let h := mkApp3 (mkConst ``Eq [2]) (mkSort 1) (q v) (q w)
  withLocalDeclD `h h fun h => do
    let t := mkApp3 (mkConst ``T) (q v) (q w) h
    withLocalDeclsDND #[(`x, t), (`y, t), (`z, t), (`w, t)] fun xs => do
      let e a b u := mkAppN (mkConst ``g) #[t, a, b, q u]
      logInfo m!"{← whnf t}, {← isDefEqGuarded xs[0]! xs[1]!}"
      logInfo m!"{← isDefEq (e xs[0]! xs[2]! v) (e xs[1]! xs[3]! w)}"
      logInfo m!"{← whnf t}, {← isDefEqGuarded xs[0]! xs[1]!}"
