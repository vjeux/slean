import Lean
/-!
spec 023 FR40: discrimination tree queries called from interpreted code (`getMatch`,
`getMatchWithExtra`, `getMatchLiberal`, `getUnify`, `mkPath`, `Key.lt`), on trees whose shapes
(chains split into sorted nodes, values replaced or pushed) are printed with the candidates'
order.

A tree's root is a hash map, and a free variable's key hashes its generated name, whose number may
differ from Lean's (spec 001 DEC-9). So the root's entries are printed sorted, the variables by their
user names, and a query that visits the whole root (a metavariable's) prints its candidates by the
root entry they come from.
-/

open Lean Meta

/-- `d` printed, its root's entries sorted. -/
def showTree (d : DiscrTree Nat) : MetaM Unit := do
  let mut entries := #[]
  for (k, c) in d.root.toList do
    let one : DiscrTree Nat := { root := ({} : PersistentHashMap ..).insert k c }
    let mut s := toString (format one)
    for decl in ← getLCtx do
      s := s.replace (toString decl.fvarId.name) (toString decl.userName)
    entries := entries.push s
  logInfo m!"{"\n".intercalate (entries.qsort (· < ·)).toList}"

/-- `r`, the candidates of a query that visits the whole root of `d`, each root entry's in their
order, the entries' groups sorted. -/
def byEntry (d : DiscrTree Nat) (r : Array Nat) : List (List Nat) :=
  let groups := d.root.toList.map fun (k, c) =>
    let own := ({ root := ({} : PersistentHashMap ..).insert k c } : DiscrTree Nat).fold (init := #[]) fun out _ v => out.push v
    r.toList.filter own.contains
  groups.toArray.qsort (fun a b => toString a < toString b) |>.toList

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
      let unify ← d.getUnify q
      let unify := if q.isMVar then m!"{unify.size}, {byEntry d unify}" else m!"{unify}"
      logInfo m!"{q}: match {← d.getMatch q}, unify {unify}, liberal {(← d.getMatchLiberal q).1}, extra {(← d.getMatchWithExtra q).map (·.2)}"
    logInfo m!"lt: {DiscrTree.Key.lt .star .other} {DiscrTree.Key.lt (.lit (.natVal 2)) (.lit (.natVal 10))} {DiscrTree.Key.lt (.const ``Nat 0) (.const ``Nat 1)} {DiscrTree.Key.lt .arrow (.lit (.strVal "a"))}"
