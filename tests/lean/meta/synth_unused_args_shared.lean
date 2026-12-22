import Lean

/-!
lean4#15639 (spec 001 FR1): type class resolution removes the unused arguments of a subgoal by
collecting the free variables of its type once, each shared subterm visited once. Synthesizing
`Decidable (True → q)` from a local `Decidable q`, where `q` shares `q ∧ q` at every level, gives
the reference's instance (its head and arity, kernel-checked) at each depth.
-/

open Lean Meta

run_meta do
  withLocalDeclD `p (mkSort .zero) fun p => do
    for depth in [4, 8, 12, 16] do
      let q := (List.range depth).foldl (fun q _ => mkApp2 (mkConst ``And) q q) p
      withLocalDecl `inst .instImplicit (mkApp (mkConst ``Decidable) q) fun inst => do
        let target := mkApp (mkConst ``Decidable) (← mkArrow (mkConst ``True) q)
        let result ← synthInstance target
        checkWithKernel (← mkLambdaFVars #[p, inst] result)
        IO.println s!"depth {depth}: {result.getAppFn.constName?} with {result.getAppNumArgs} arguments"
        IO.println s!"depth {depth}: type {← isDefEq (← inferType result) target}"
