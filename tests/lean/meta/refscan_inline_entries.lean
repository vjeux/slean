import Lean
open Lean Meta

/-!
spec 040 FR33 (calls from code Lean exports for inlining count): entries for declarations that
inlined user code calls by name — `DiscrTree.Trie.foldM` (through `DiscrTree.foldM`/`fold`),
`viewSubexpr`'s `viewAux`, `instantiateLevelParamsArray`'s `getParamSubstArray`,
`CheckAssignmentQuick.check`'s `checkImpl`, `typeOccursCheck`'s implementation, `letToHave`'s
`whenCheck`, the `CheckAssignment` cache and the `unusedDecidableInType` linter's
`findConstValOfKind?` — run here from user code, as the reference's.
-/

def tree : MetaM (DiscrTree Nat) := do
  let mut d : DiscrTree Nat := {}
  for (e, v) in [(mkNatLit 1, 1), (mkNatLit 2, 2), (mkApp (mkConst ``Nat.succ) (mkNatLit 1), 3),
      (mkConst ``Nat.zero, 4), (mkNatLit 1, 5)] do
    d ← d.insert e v
  return d

#eval show MetaM Unit from do
  let d ← tree
  let r ← d.foldM (init := ([] : List (Nat × Nat))) fun acc ks v => do
    IO.println s!"visit {v} under {ks.size} keys"
    return (ks.size, v) :: acc
  IO.println s!"foldM: {r}"
  IO.println s!"fold: {d.fold (fun acc ks v => acc + ks.size * 10 + v) 0}"
  IO.println s!"values: {d.values}"

#eval show MetaM Unit from do
  let nat := mkConst ``Nat
  let e := mkLambda `x .default nat (mkLambda `y .default nat (mkApp2 (mkConst ``Nat.add) (mkBVar 1) (mkBVar 0)))
  for p in [SubExpr.Pos.root, SubExpr.Pos.root.pushBindingBody,
      SubExpr.Pos.root.pushBindingBody.pushBindingBody,
      SubExpr.Pos.root.pushBindingBody.pushBindingBody.pushAppArg,
      SubExpr.Pos.root.pushBindingDomain, SubExpr.Pos.root.pushType] do
    viewSubexpr (fun fvars s => do
      IO.println s!"{p}: {fvars.size} fvars, {← ppExpr s} : {← ppExpr (← inferType s)}") p e

#eval show MetaM Unit from do
  let e := mkConst `f [mkLevelParam `u, mkLevelParam `v, mkLevelParam `w, mkLevelMax (mkLevelParam `v) (mkLevelParam `u)]
  IO.println (e.instantiateLevelParamsArray #[`u, `v] #[Level.one, Level.zero])
  IO.println (e.instantiateLevelParamsArray #[`v, `u, `v] #[Level.one, Level.zero, Level.one])
  IO.println (e.instantiateLevelParamsArray #[`u, `v, `w] #[Level.one])
  IO.println (e.instantiateLevelParamsArray #[] #[Level.one])

#eval show MetaM Unit from do
  let nat := mkConst ``Nat
  withLocalDeclD `a nat fun a => do
    let m ← mkFreshExprMVar nat
    let mvarId := m.mvarId!
    let decl ← mvarId.getDecl
    let mctx ← getMCtx
    let lctx ← getLCtx
    for e in [mkNatLit 3, a, mkApp2 (mkConst ``Nat.add) a (mkNatLit 1), m, mkApp (mkConst ``Nat.succ) m] do
      IO.println s!"quick {← ppExpr e}: {CheckAssignmentQuick.check false mctx lctx decl mvarId #[] e} {CheckAssignmentQuick.check true mctx lctx decl mvarId #[a] e}"
    -- assignments that go through checkAssignment and its cache
    let n ← mkFreshExprMVar nat
    IO.println s!"defeq: {← isDefEq n (mkApp2 (mkConst ``Nat.add) (mkNatLit 2) (mkNatLit 2))} {← isDefEq m (mkApp (mkConst ``Nat.succ) n)}"
    IO.println s!"assigned: {← ppExpr (← instantiateMVars m)}"

#eval show MetaM Unit from do
  let nat := mkConst ``Nat
  let e := mkLet `x nat (mkNatLit 1) (mkLet `y nat (mkApp2 (mkConst ``Nat.add) (mkBVar 0) (mkNatLit 2)) (mkApp2 (mkConst ``Nat.add) (mkBVar 1) (mkBVar 0)))
  IO.println (← ppExpr (← letToHave e))
  let e' := mkLambda `n .default nat (mkLet `x nat (mkBVar 0) (mkApp (mkConst ``Nat.succ) (mkBVar 0)))
  IO.println (← ppExpr (← letToHave e'))

set_option linter.extra.unusedDecidableInType true in
theorem dec_unused (p : Prop) [Decidable p] (n : Nat) : n + 0 = n := Nat.add_zero n
