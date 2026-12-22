import Lean
/-!
spec 023 FR83: a subgoal the native type class resolution makes under a goal's binders it does not
use (`∀ n, Foo Nat` for `Bar Nat n`) goes through `removeUnusedArguments?`, as in Lean's: the type
without them and its transformer are in the trace.
-/

class Foo (α : Type) where
  x : Nat

instance instFooNat : Foo Nat := ⟨1⟩

class Bar (α : Type) (n : Nat) : Prop

instance instBar {α : Type} [Foo α] (n : Nat) : Bar α n := ⟨⟩

open Lean Meta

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
  let bar := mkApp2 (mkConst ``Bar) (mkConst ``Nat) (mkBVar 0)
  search (mkForall `n .default (mkConst ``Nat) bar)
