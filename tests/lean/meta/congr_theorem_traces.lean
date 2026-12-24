import Lean
open Lean Meta
/-! spec 027 FR68: what the makers of congruence theorems trace: each `subst` of a cast with its goals, the applications that
are built and the type class queries, under binders, whose variables the messages name. -/

axiom two (p : Prop) [inst : Decidable p] (b : Bool) [inst2 : Decidable (decide p = b)]
  (h : if decide p = b then True else True) : Nat
axiom proofs (n : Nat) (h : n = n) (k : h = h → n < 3) (v : Fin n) (hv : v.val < n ∧ n = n) : Fin n

/-- `k`, with the trace class `cls` on in it alone. -/
def traced (cls : Name) (k : MetaM α) : MetaM Unit :=
  withOptions (fun o => o.setBool (`trace ++ cls) true) (discard k)

run_meta traced `Meta.Tactic.subst (mkCongrSimp? (mkConst ``two))
run_meta traced `Meta.Tactic.subst (mkCongrSimp? (mkConst ``proofs))
run_meta traced `Meta.appBuilder (mkCongrSimp? (mkConst ``two))
run_meta traced `Meta.synthInstance (mkCongrSimp? (mkConst ``two))
run_meta traced `Meta.appBuilder (mkHCongr (mkConst ``two))
run_meta traced `Meta.isDefEq (mkHCongr (mkConst ``proofs))
set_option tactic.hygienic false in
run_meta traced `Meta.appBuilder (mkCongrSimp? (mkConst ``two))
-- (The new hypothesis is `h_1` where the goal has an `h`.)
set_option tactic.hygienic false in
run_meta do
  let d := mkConst ``Decidable
  withLocalDeclsDND #[(`h, mkSort 0), (`h_1, mkSort 0)] fun ps =>
    traced `Meta.Tactic.subst (mkCongrSimp? (mkConst ``two))
  withLocalDeclD `D (← mkArrow (mkSort 0) (mkSort 0)) fun D =>
    withLocalDeclD `f (.forallE `h (mkSort 0) (.forallE `d (mkApp d (.bvar 0)) (.forallE `x (mkApp D (mkApp2 (mkConst ``decide) (.bvar 1) (.bvar 0) |> fun b => mkApp3 (mkConst ``Eq [1]) (mkConst ``Bool) b (mkConst ``true))) (mkSort 0) .default) .instImplicit) .default) fun f =>
      traced `Meta.Tactic.subst (mkCongrSimp? f)
run_meta do
  withLocalDeclD `q (mkSort 0) fun q => withLocalDecl `i .instImplicit (mkApp (mkConst ``Decidable) q) fun i => do
    let f := mkApp2 (mkConst ``two) q i
    traced `Meta.Tactic.subst (mkCongrSimp? f)
    traced `Meta.appBuilder (mkCongrSimp? f)
    traced `Meta.synthInstance (mkCongrSimp? f)
