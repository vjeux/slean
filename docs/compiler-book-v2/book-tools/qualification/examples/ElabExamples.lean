import Lean
open Lean Meta
set_option pp.explicit true in
#check (fun x => x + 1 : Nat → Nat)
set_option pp.explicit true in
#check id 5
run_meta do
  let n := mkConst ``Nat
  let arrow ← mkArrow n n
  for inside in [false, true] do
    let outer ← mkFreshExprMVar arrow
    withLocalDeclD `a n fun a => do
      let m ← if inside then mkFreshExprMVar arrow else pure outer
      let lhs := mkApp m a
      let rhs := mkApp2 (mkConst ``Nat.add) a a
      let ok ← isDefEq lhs rhs
      guard ok
      let sol ← instantiateMVars m
      logInfo m!"inside={inside}: {sol}"
  let m ← mkFreshExprMVar n
  let cyc ← isDefEq m (mkApp (mkConst ``Nat.succ) m)
  guard (!cyc)
  logInfo m!"cyclic assignment succeeded = {cyc}"
