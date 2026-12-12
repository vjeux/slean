import Lean
open Lean Meta

/-!
spec 026 FR8: the Meta caches' keys hash and compare as Lean's instances do. `inferType`'s and
`whnf`'s keys use `Expr.equal`, so terms that differ only in a binder name deep inside are
different keys (the second type keeps its own binder names); `isDefEq`'s keys, the
function-information cache's keys (`nargs?` included) and discrimination tree keys tell apart terms
that differ only in a deep subterm.
-/

def deep (n : Nat) (leaf : Expr) : Expr :=
  (List.range n).foldl (fun e _ => mkApp (mkConst ``Nat.succ) e) leaf

#eval show MetaM Unit from do
  -- binder names only, under ten binders: `fun u … u => fun (α : Type) (a : α) => a` and the
  -- same with `β`/`b`
  let mk (t x : Name) : Expr :=
    (List.range 10).foldr (fun _ e => mkLambda `u .default (mkConst ``Nat) e)
      (mkLambda t .default (mkSort Level.one) (mkLambda x .default (mkBVar 0) (mkBVar 0)))
  let wrap (e : Expr) : Expr :=
    (List.range 20).foldl (fun e _ => mkApp2 (mkConst ``id [Level.one]) (mkConst ``Nat) e) e
  for (t, x) in [(`α, `a), (`β, `b), (`α, `a)] do
    IO.println s!"inferType {t}: {← ppExpr (← inferType (mk t x))}"
  IO.println s!"whnf: {← ppExpr (← whnf (wrap (mkNatLit 3)))}"
  -- deep subterms: `isDefEq` answers cached per pair
  for (a, b) in [(1, 1), (1, 2), (2, 2), (1, 1)] do
    IO.println s!"isDefEq {a} {b}: {← isDefEq (deep 30 (mkNatLit a)) (deep 30 (mkNatLit b))}"
  -- function information with and without an arity
  let f := mkConst ``Nat.add
  IO.println s!"funInfo: {(← getFunInfo f).paramInfo.size} {(← getFunInfoNArgs f 1).paramInfo.size} {(← getFunInfo f).paramInfo.size}"
  -- discrimination tree keys of terms that differ in a deep subterm
  let mut d : DiscrTree Nat := {}
  for (i, e) in [(0, deep 12 (mkNatLit 0)), (1, deep 12 (mkConst ``Nat.zero)),
      (2, mkApp2 (mkConst ``Nat.add) (deep 5 (mkNatLit 0)) (mkNatLit 7))] do
    d ← d.insert e i
  for e in [deep 12 (mkNatLit 0), deep 12 (mkConst ``Nat.zero), deep 11 (mkNatLit 0),
      mkApp2 (mkConst ``Nat.add) (deep 5 (mkNatLit 0)) (mkNatLit 7)] do
    IO.println s!"getMatch: {← d.getMatch e}"
