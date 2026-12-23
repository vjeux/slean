import Lean

/-! An instance search inside the reduction of a `match`. While `whnf` reduces a `match`'s scrutinee it
also unfolds definitions such as `@[match_pattern]` ones. Up to Lean v4.35.0 an instance search that
starts there does too, so it finds `C 2` for `C two`; from v4.36.0 on it does not. -/

class C (n : Nat) where
  x : Nat
@[match_pattern] def two : Nat := 2
@[reducible] instance : C 2 := ⟨1⟩
def kind (n : Nat) : Nat := match n with | 0 => 10 | _+1 => 20

open Lean Meta in
run_meta
  for (name, t) in [("reducible", TransparencyMode.reducible), ("instances", .instances),
      ("implicit", .implicit), ("default", .default)] do
    let i ← mkFreshExprMVar (mkApp (mkConst ``C) (mkConst ``two)) (kind := .synthetic)
    let a := mkApp2 (mkConst ``C.x) (mkConst ``two) i
    withLocalDeclD `h (← mkEq a (mkNatLit 1)) fun h => do
      -- `h` is a proof of `C.x two ?i = 1`: `Eq.rec` reduces if its sides unify, which needs `?i`.
      let motive := .lam `b (mkConst ``Nat) (.lam `h (← mkEq a (.bvar 0)) (mkConst ``Nat) .default) .default
      let d := mkApp6 (mkConst ``Eq.rec [1, 1]) (mkConst ``Nat) a motive (mkNatLit 5) (mkNatLit 1) h
      let some v := (← getConstInfo ``kind).value? | return
      logInfo m!"{name}: {← withTransparency t <| do return (← whnf (v.beta #[d])).isRawNatLit || (← whnf (v.beta #[d])).isAppOf ``OfNat.ofNat}"
