import Lean
/-! spec 001 FR5: what slean's engine does counts no more heartbeats than what stock Lean does for it, where a kind of step
comes by very often. `simp` with a rule that permutes compares two terms (`acLt`). Until Dec 24, 2026, a step on two terms with
bound variables, which Lean doesn't reduce first, was charged like one on two that it does, and a proof near `maxHeartbeats`
failed in slean alone.

The number after the name is its count in stock Lean v4.36.0; v4.33 and v4.34 take up to 7% more. -/
open Lean Meta Elab Command
set_option linter.all false

/-- Whether `x`, done once before, counts at most a twentieth more than `count`. -/
def cost (name : String) (count : Nat) (x : MetaM Unit) : MetaM Unit := do
  let count := if version.minor < 35 then count * 107 / 100 else count
  let ask : MetaM Unit := withoutModifyingState do
    modifyThe Meta.State fun s => { s with cache := {} }
    x
  ask
  let start ← IO.getNumHeartbeats
  ask
  let n := (← IO.getNumHeartbeats) - start
  let says := if n ≤ count + count / 20 then "no more than in Lean" else s!"{n}, more than in Lean"
  IO.println s!"{name}: {says}"

set_option maxHeartbeats 0

/-! A rule that permutes, under binders -/
opaque K : ((Nat → Nat → Nat) → Nat → Nat → Nat) → Nat
def bound (n i : Nat) : Expr := match n with
  | 0 => mkBVar (i % 2)
  | n + 1 => mkApp2 (mkBVar 2) (bound n (2 * i)) (bound n (i + 1))
run_meta do
  let nat := mkConst ``Nat
  let thms ← ({} : SimpTheorems).addConst ``Nat.mul_left_comm
  let ctx : Simp.Context ← Simp.mkContext {} (simpTheorems := #[thms]) (congrTheorems := {})
  let two ← mkArrow nat (← mkArrow nat nat)
  let lams (e : Expr) := mkLambda `f .default two (mkLambda `a .default nat (mkLambda `b .default nat e))
  let k (i : Nat) := mkApp (mkConst ``K) (lams (bound 3 i))
  withLocalDeclD `x nat fun x => cost "a rule that permutes" 319043 <| discard <| simp (mkNatMul (k 0) (mkNatMul (k 1) x)) ctx
