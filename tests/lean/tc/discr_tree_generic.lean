import Lean
/-!
spec 023 FR40: discrimination tree queries called from interpreted code (`getMatch`,
`getMatchWithExtra`, `getMatchLiberal`, `getUnify`, `mkPath`, `Key.lt`), on trees whose shapes
(chains split into sorted nodes, values replaced or pushed) are printed with the candidates'
order.
-/

open Lean Meta

def showTree (d : DiscrTree Nat) : MetaM Unit :=
  logInfo m!"{format d}"

#eval show MetaM Unit from do
  let nat := mkConst ``Nat
  withLocalDeclD `x nat fun x => do
  withLocalDeclD `f (← mkArrow nat nat) fun f => do
    let m1 ← mkFreshExprMVar nat
    let m2 ← mkFreshExprMVar nat
    let add (a b : Expr) := mkAppN (mkConst ``Nat.add) #[a, b]
    let es : Array (Expr × Nat) := #[
      (add (mkNatLit 1) (mkNatLit 2), 1),
      (add (mkNatLit 1) x, 2),
      (add m1 (mkNatLit 2), 3),
      (add m1 m2, 4),
      (mkApp f x, 5),
      (mkApp f (mkNatLit 7), 6),
      (x, 7),
      (mkNatLit 3, 8),
      (← mkArrow nat nat, 9),
      (add (mkNatLit 1) (mkNatLit 2), 1),  -- an equal value at the same path: replaced
      (add (mkNatLit 1) (mkNatLit 2), 10), -- another value at the same path: pushed
      (mkProj ``Prod 0 (← mkAppM ``Prod.mk #[x, x]), 11),
      (mkStrLit "s", 12),
      (m1, 13)]
    let mut d : DiscrTree Nat := {}
    for (e, v) in es do
      logInfo m!"path of {e}: {← DiscrTree.mkPath e}"
      d ← d.insert e v
    showTree d
    let mut d2 : DiscrTree Nat := {}
    for (e, v) in es do
      d2 ← d2.insertIfSpecific e v
    showTree d2
    let d3 := (DiscrTree.empty : DiscrTree Nat).insertKeyValue #[.const ``Nat.add 2, .lit (.natVal 1), .star] 20
    let d3 := d3.insertKeyValue #[.const ``Nat.add 2, .star, .lit (.natVal 1)] 21
    let d3 := d3.insertKeyValue #[.const ``Nat.add 2, .lit (.natVal 1), .star] 22
    showTree d3
    for q in [add (mkNatLit 1) (mkNatLit 2), add (mkNatLit 1) x, add x x, mkApp f x, x, m1,
              add m2 (mkNatLit 5), mkNatLit 3, ← mkArrow nat nat] do
      logInfo m!"{q}: match {← d.getMatch q}, unify {← d.getUnify q}, liberal {(← d.getMatchLiberal q).1}, extra {(← d.getMatchWithExtra q).map (·.2)}"
    logInfo m!"lt: {DiscrTree.Key.lt .star .other} {DiscrTree.Key.lt (.lit (.natVal 2)) (.lit (.natVal 10))} {DiscrTree.Key.lt (.const ``Nat 0) (.const ``Nat 1)} {DiscrTree.Key.lt .arrow (.lit (.strVal "a"))}"
