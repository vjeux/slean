import Lean
open Lean Meta

/-! spec 001 FR5: Rust code that loops without allocating Lean objects charges heartbeats per
step. The walks behind a metavariable assignment (`CheckAssignmentQuick`, `CheckAssignment`,
`typeOccursCheck`, `occursCheck`) and `synthInstance`'s `mkTableKey` are Lean code over hash sets
in Lean, allocating per node they visit; slean's Rust walks allocate nothing per node and charge
per node instead. Without that, a doomed type class search over ever deeper terms ran several
times more steps than Lean before `synthInstance.maxHeartbeats` stopped it (a real project's
coercion search: 2.4 s in Lean, 226 s in slean).

Each case prints whether the heartbeats an operation on an `n`-deep tower uses reach a bound per
node far below Lean's own count (measured: assigning `?y := succⁿ ?x` uses about 5n in Lean, the
same with the context restriction of the full check about 11n, an `mvar := mvar` assignment over a
type of that depth about 3n, and the type class problem about 54n; slean before the per-node
charges used a constant, under 40, for the first and third, about n for the second, and 15n for
the fourth). -/

/-- `Nat.succ (Nat.succ (… e))`, `n` deep. -/
def succTower : Nat → Expr → Expr
  | 0, e => e
  | n + 1, e => mkApp (mkConst ``Nat.succ) (succTower n e)

/-- The heartbeats `x` uses. -/
def heartbeatsOf (x : MetaM Unit) : MetaM Nat := do
  let h0 ← IO.getNumHeartbeats
  x
  let h1 ← IO.getNumHeartbeats
  return h1 - h0

/-- Prints whether `used` reaches `k` heartbeats per node of an `n`-deep tower. -/
def report (what : String) (n used k : Nat) : MetaM Unit :=
  IO.println s!"{what} {n}: at least {k} per node: {decide (used ≥ k * n)}"

-- `?y := succⁿ ?x`: `CheckAssignmentQuick` visits every node.
#eval show MetaM Unit from do
  for n in [100, 1000, 4000] do
    let x ← mkFreshExprMVar (mkConst ``Nat)
    let y ← mkFreshExprMVar (mkConst ``Nat)
    let used ← heartbeatsOf do
      unless ← isDefEq y (succTower n x) do throwError "not assigned"
    report "quick check" n used 2

-- `?y`, declared outside `x`'s scope, `:= succⁿ ?z` with `?z` declared inside it: the quick check
-- fails on `?z`, and the full `checkAssignment` restricts `?z`'s context, caching every node.
#eval show MetaM Unit from do
  for n in [100, 1000, 4000] do
    let y ← mkFreshExprMVar (mkConst ``Nat)
    let used ← withLocalDeclD `x (mkConst ``Nat) fun _ => do
      let z ← mkFreshExprMVar (mkConst ``Nat)
      heartbeatsOf do
        unless ← isDefEq y (succTower n z) do throwError "not assigned"
    report "full check" n used 4

-- `?y := ?v` with both of type `Fin (succⁿ ?w)`.
#eval show MetaM Unit from do
  for n in [100, 1000, 4000] do
    let w ← mkFreshExprMVar (mkConst ``Nat)
    let fin ← mkAppM ``Fin #[succTower n w]
    let y ← mkFreshExprMVar fin
    let v ← mkFreshExprMVar fin
    let used ← heartbeatsOf do
      unless ← isDefEq y v do throwError "not assigned"
    report "mvar := mvar" n used 1

-- `Inhabited (Fin (succⁿ ?x))`: `mkTableKey` and the assignments of the search walk the tower.
#eval show MetaM Unit from do
  for n in [100, 1000, 4000] do
    let x ← mkFreshExprMVar (mkConst ``Nat)
    let ty ← mkAppM ``Inhabited #[← mkAppM ``Fin #[succTower n x]]
    let used ← heartbeatsOf do
      let _ ← synthInstance? ty
    report "type class search" n used 20

-- `collectForwardDeps #[x]` with `h : Fin (succⁿ x)` in context: `DependsOn` walks `h`'s type.
-- Lean uses about 3n, slean before the per-node charge of its `DependsOn` set a constant.
#eval show MetaM Unit from do
  for n in [100, 1000, 4000] do
    withLocalDeclD `x (mkConst ``Nat) fun x => do
      withLocalDeclD `h (← mkAppM ``Fin #[succTower n x]) fun _ => do
        let used ← heartbeatsOf do
          let _ ← collectForwardDeps #[x] false
        report "collectForwardDeps" n used 1

-- reverting `x` over `h : Fin (succⁿ x)`: Lean about 4n, slean before about n.
#eval show MetaM Unit from do
  for n in [100, 1000, 4000] do
    withLocalDeclD `x (mkConst ``Nat) fun x => do
      withLocalDeclD `h (← mkAppM ``Fin #[succTower n x]) fun _ => do
        let g ← mkFreshExprMVar (mkConst ``True)
        let used ← heartbeatsOf do
          let _ ← g.mvarId!.revert #[x.fvarId!]
        report "revert" n used 2

-- `Core.betaReduce` and `zetaReduce` (Lean's `Core.transform`/`Meta.transform`) on `succⁿ y`:
-- Lean about 12n each, slean before its per-visit charge about 2n.
set_option maxRecDepth 100000 in
#eval show MetaM Unit from do
  for n in [100, 1000] do
    withLocalDeclD `y (mkConst ``Nat) fun y => do
      let t := succTower n y
      let used ← heartbeatsOf do
        let _ ← Core.betaReduce t
      report "betaReduce" n used 4
      let used ← heartbeatsOf do
        let _ ← zetaReduce t
      report "zetaReduce" n used 4

-- `DiscrTree.mkPath` of `y + (y + (… + y))`: Lean about 16.5 per key, slean before its per-key
-- charge about 3.3 (the bound is per key here).
#eval show MetaM Unit from do
  for n in [100, 400] do
    withLocalDeclD `y (mkConst ``Nat) fun y => do
      let mut t := y
      for _ in [0:n] do
        t ← mkAppM ``HAdd.hAdd #[y, t]
      let keys ← DiscrTree.mkPath t
      let used ← heartbeatsOf do
        let _ ← DiscrTree.mkPath t
      report "mkPath (per key)" keys.size used 8

-- `getUnify` on the instance index for `Inhabited (List Nat)`, 100 calls: Lean about 41 per call,
-- slean before its per-call charge about 7 (the bound is per call here).
#eval show MetaM Unit from do
  let idx ← getGlobalInstancesIndex
  let g ← mkAppM ``Inhabited #[← mkAppM ``List #[mkConst ``Nat]]
  let used ← heartbeatsOf do
    for _ in [0:100] do
      let _ ← idx.getUnify g
  report "getUnify (per call)" 100 used 15
