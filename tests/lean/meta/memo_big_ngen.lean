import Lean

/-!
spec 027 FR12: the name generator's index is a `Nat`, past a machine word too, as stock Lean's
is: a replay memo may move it there (a proof stock Lean would never finish can replay the names
of a subproblem exponentially often). Fresh names are minted from an index past 2^64, and
unifications that open binders (minting names) are asked again and again there, with the memo
replaying their name counts; the names and answers are reference Lean's.
-/

def walk : Nat → Nat → Nat
  | 0, x => x
  | n + 1, x => walk n x

set_option maxHeartbeats 0

open Lean Meta in
#eval show MetaM Unit from do
  modifyThe Core.State fun s => { s with ngen := { s.ngen with idx := 2 ^ 64 + 5 } }
  let n ← mkFreshId
  logInfo m!"{n}"
  withLocalDeclD `x (mkConst ``Nat) fun x => do
    let f := mkLambda `y .default (mkConst ``Nat) (mkApp2 (mkConst ``walk) (mkNatLit 300) (.bvar 0))
    let g := mkLambda `z .default (mkConst ``Nat) (.bvar 0)
    for _ in [0:5] do
      logInfo m!"{← isDefEq f g} {← isDefEq (mkApp2 (mkConst ``walk) (mkNatLit 300) x) x}"
  let m ← mkFreshId
  logInfo m!"{decide (m.components.length = n.components.length)}"
