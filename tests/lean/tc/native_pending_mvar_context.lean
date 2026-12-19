import Lean

/-!
spec 023 FR83: native type class resolution resolves a pending instance with the metavariable's
own local instances, as Lean's `synthPending` does (`mvarId.withContext`), not with the goal
binders the resolution entered since: `instK`'s subgoals are made outside the goal's telescope
(`getSubgoals lctx localInsts xs`). Resolving `∀ [h : Bar Nat], K (Bar.val Nat instBarNat)` with
`instK` resolves its pending `[Bar ?α]` argument without `h` and succeeds, as in Lean.
-/

open Lean Meta

class Bar (α : Type) where
  val : Nat

instance instBarNat : Bar Nat := ⟨5⟩

class K (n : Nat) : Prop

instance instK {α : Type} [b : Bar α] : K (@Bar.val α b) := ⟨⟩

/-- The names resolving `type` takes from the generator, and whether it found an instance. -/
def names (type : Expr) : MetaM (Nat × Bool) := do
  let before ← mkFreshId
  let r ← synthInstance? type
  let after ← mkFreshId
  match before, after with
  | .num _ a, .num _ b => return (b - a - 1, r.isSome)
  | _, _ => throwError "unexpected names {before} {after}"

#eval show MetaM Unit from do
  let barNat := mkApp (mkConst ``Bar) (mkConst ``Nat)
  let k := mkApp (mkConst ``K) (mkApp2 (mkConst ``Bar.val) (mkConst ``Nat) (mkConst ``instBarNat))
  IO.println s!"∀ [h : Bar Nat], K (Bar.val Nat instBarNat): {← names (mkForall `h .instImplicit barNat k)}"
