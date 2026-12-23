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

/-- What the search for `type` found, the unfoldings it counted and its steps. How many names it took
from the generator may differ (spec 001 DEC-9). -/
def search (type : Expr) : MetaM Unit := do
  let opts := diagnostics.set (← getOptions) true
  let opts := opts.setBool `trace.Meta.synthInstance true |>.setBool `trace.Meta.synthInstance.unusedArgs true
  let before := (← get).diag.unfoldCounter
  let r ← withOptions (fun _ => opts) <| synthInstance? type
  let counted := (← get).diag.unfoldCounter.foldl (init := #[]) fun out n c =>
    let c := c - (before.find? n |>.getD 0)
    if c == 0 then out else out.push s!"{n} {c}"
  logInfo m!"found {r}, unfolded {counted.qsort (· < ·)}"

#eval show MetaM Unit from do
  let barNat := mkApp (mkConst ``Bar) (mkConst ``Nat)
  let k := mkApp (mkConst ``K) (mkApp2 (mkConst ``Bar.val) (mkConst ``Nat) (mkConst ``instBarNat))
  search (mkForall `h .instImplicit barNat k)
