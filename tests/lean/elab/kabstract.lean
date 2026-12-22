import Lean
open Lean Meta

/-!
spec 001 FR1/FR3, spec 004 FR9: `kabstract` (Lean.Meta.KAbstract, ported in
crates/slean-meta/src/kabstract.rs) abstracts the instances of a pattern as Lean does: every
occurrence, the chosen ones (`Occurrences.pos`/`.neg`, counted from 1 in traversal order, the
metavariable context restored after a skipped match), a free-variable pattern, and terms under
binders (loose bound variables are not matched); `rw (occs := …)` and `generalize` go through it.
-/

#eval show MetaM Unit from do
  withLocalDeclD `x (mkConst ``Nat) fun x => do
    let two := mkNatLit 2
    let e := mkApp2 (mkConst ``Nat.add) (mkApp2 (mkConst ``Nat.add) x two) (mkApp2 (mkConst ``Nat.mul) two x)
    IO.println s!"{← ppExpr (← kabstract e two)}"
    IO.println s!"{← ppExpr (← kabstract e two (.pos [2]))}"
    IO.println s!"{← ppExpr (← kabstract e two (.neg [1]))}"
    IO.println s!"{← ppExpr (← kabstract e x)}"
    IO.println s!"{← ppExpr (← kabstract e x (.pos [1]))}"
    -- Under a binder: `fun y => y + x + 2`.
    let lam := mkLambda `y .default (mkConst ``Nat) (mkApp2 (mkConst ``Nat.add) (mkApp2 (mkConst ``Nat.add) (mkBVar 0) x) two)
    IO.println s!"{← ppExpr (← kabstract lam two)}"
    -- A pattern with a metavariable: the first match assigns it.
    let m ← mkFreshExprMVar (mkConst ``Nat)
    let r ← kabstract e (mkApp2 (mkConst ``Nat.add) x m)
    IO.println s!"{← ppExpr r} {← ppExpr (← instantiateMVars m)}"

example (a b : Nat) (h : a = b) : a + a + a = b + a + b := by
  rw (occs := .pos [1, 3]) [h]

example (a b : Nat) (h : a = b) : a * 2 + a = b * 2 + a := by
  rw (occs := .pos [1]) [h]

example (a : Nat) (f : Nat → Nat) : f (a + 1) = f (a + 1) := by
  generalize a + 1 = n
  rfl
