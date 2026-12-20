import Lean

/-!
spec 027 FR20: `MetaCtx::unfold_ok` must bypass `GlueSession::unfold` whenever a custom
`canUnfold?` predicate (`withCanUnfoldPred`, used e.g. by Mathlib's `fun_prop`) is installed,
so an earlier default `whnf` verdict never overrides the custom predicate in either direction.
-/

@[reducible] def CustomCanUnfoldTest.myRed (x : Nat) : Nat := x
def CustomCanUnfoldTest.mySemi (x : Nat) : Nat := x

open Lean Meta in
#eval show MetaM Unit from do
  withLocalDeclD `x (mkConst ``Nat) fun x => do
    let eRed := mkApp (mkConst ``CustomCanUnfoldTest.myRed) x
    let eSemi := mkApp (mkConst ``CustomCanUnfoldTest.mySemi) x
    let r1 ← whnfR eRed
    let s1 ← whnfR eSemi
    let r2 ← withCanUnfoldPred (fun _ _ => pure false) (whnfR eRed)
    let s2 ← withCanUnfoldPred (fun _ _ => pure true) (whnfR eSemi)
    IO.println s!"r1={r1 == x} r2_blocked={r2 == eRed} | s1_blocked={s1 == eSemi} s2_unfolded={s2 == x}"
