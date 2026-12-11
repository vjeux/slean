import Lean
open Lean Meta

/-!
spec 001 FR1/FR3, spec 004 FR9: nested tuples (Lean.Meta.ProdN and Lean.Meta.PProdN, ported in
crates/slean-meta/src/prod_n.rs): `mkProdN`, `mkProdMkN`, `getProdFields`, `PProdN.pack`/`mk`
over types and propositions (`And`), `proj`/`projs`/`projM`, `unpack`, `packLambdas`,
`mkLambdas`, `stripProjs` and `reduceProjs`, and the mutual structural recursion that packs its
motives with them.
-/

#eval show MetaM Unit from do
  let nat := mkConst ``Nat
  let bool := mkConst ``Bool
  let ty ← mkProdN #[nat, bool, nat] Level.zero
  IO.println s!"{← ppExpr ty}"
  let (t, tt) ← mkProdMkN #[mkNatLit 1, mkConst ``Bool.true, mkNatLit 2] Level.zero
  IO.println s!"{← ppExpr t} : {← ppExpr tt}"
  let (f, fty, s, sty) ← getProdFields t tt
  IO.println s!"{← ppExpr f} {← ppExpr fty} {← ppExpr s} {← ppExpr sty}"
  IO.println s!"{← ppExpr (← mkProdN #[] Level.zero)}"
  let p ← PProdN.pack Level.one #[nat, bool, nat]
  IO.println s!"{← ppExpr p}"
  let q ← PProdN.pack Level.zero #[mkConst ``True, mkConst ``False]
  IO.println s!"{← ppExpr q}"
  IO.println s!"{← ppExpr (← PProdN.pack Level.zero #[])} {← ppExpr (← PProdN.pack Level.one #[])}"
  let v ← PProdN.mk Level.one #[mkNatLit 1, mkConst ``Bool.true, mkNatLit 2]
  IO.println s!"{← ppExpr v}"
  let vt ← inferType v
  for e in PProdN.projs 3 vt v do
    IO.println s!"{← ppExpr e} ~> {← ppExpr (← PProdN.reduceProjs e)}"
  IO.println s!"{← ppExpr (← PProdN.projM 3 2 v)} {← ppExpr (PProdN.stripProjs (PProdN.proj 3 1 vt v))}"
  IO.println s!"{(← PProdN.unpack p 3).size} {(← PProdN.unpack p 2).size} {(← PProdN.unpack (mkConst ``True) 2).size}"
  let lamTy ← mkArrow nat (mkSort Level.one)
  let packed ← PProdN.packLambdas lamTy #[.lam `x nat nat .default, .lam `x nat bool .default]
  IO.println s!"{← ppExpr packed}"
  let fnTy ← mkArrow nat nat
  let mks ← PProdN.mkLambdas fnTy #[.lam `x nat (mkNatLit 0) .default, .lam `x nat (.bvar 0) .default]
  IO.println s!"{← ppExpr mks}"

mutual
inductive Tree where
  | node : Forest → Tree
inductive Forest where
  | nil : Forest
  | cons : Tree → Forest → Forest
end

mutual
def Tree.size : Tree → Nat
  | .node f => f.size + 1
def Forest.size : Forest → Nat
  | .nil => 0
  | .cons t f => t.size + f.size
end

#eval (Tree.node (.cons (.node .nil) .nil)).size
theorem Tree.size_pos (t : Tree) : 0 < t.size := by cases t; simp [Tree.size]
