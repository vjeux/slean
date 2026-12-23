import Lean

/-!
spec 023 FR83: native type class resolution works out the key of an argument whose discrimination
tree edge is a star, as Lean's `getUnify` does (`getUnifyKeyArgs` before `visitStar`): reducing
`g 1` (smart unfolding through `g`'s `match`) counts its unfoldings, though any argument matches the
instance's star.
-/

open Lean Meta

@[reducible] def g : Nat → List Nat
  | 0 => []
  | n + 1 => n :: g n

class C (l : List Nat) (n : Nat) : Prop

instance instC (l : List Nat) : C l 0 := ⟨⟩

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
  let ty := mkApp2 (mkConst ``C) (mkApp (mkConst ``g) (mkNatLit 1)) (mkNatLit 0)
  search ty
