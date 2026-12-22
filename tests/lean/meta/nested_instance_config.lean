import Lean

/-! An instance search that starts inside a unification. Up to Lean v4.35.0 it keeps the
unification's settings, so with `beta := false` the class `C ((fun x => x) 3)` has no instance; from
v4.36.0 on it runs with settings of its own. -/

class C (n : Nat) where
  x : Nat
@[reducible] instance (n : Nat) : C (n + 1) := ⟨n⟩

open Lean Meta in
run_meta
  let id3 := mkApp (.lam `x (mkConst ``Nat) (.bvar 0) .default) (mkNatLit 3)
  for (what, f) in [("the defaults", id), ("beta off", fun (c : Config) => { c with beta := false }),
      ("the defaults again", id)] do
    let i ← mkFreshExprMVar (mkApp (mkConst ``C) id3) (kind := .synthetic)
    let r ← withConfig f <| withTransparency .instances <|
      isDefEq (mkApp2 (mkConst ``C.x) id3 i) (mkNatLit 2)
    logInfo m!"{what}: {r}"
    resetSynthInstanceCache
