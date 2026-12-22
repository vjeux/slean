import Lean
/-!
spec 023 FR109: what `mkAppM` and its like say of arguments they cannot place: the function, and the arguments as the array
they came in, however many and however long.
-/
open Lean Meta Elab
run_meta do
  let long := (List.range 12).toArray.map fun n => mkApp2 (mkConst ``Nat.add) (mkNatLit n) (mkNatLit (n + 1000000))
  for (n, act) in [("mkAppM", mkAppM ``Nat.add #[mkNatLit 1, mkNatLit 2, mkNatLit 3]), ("mkAppM, no function", mkAppM ``Nat.zero #[mkNatLit 1]),
      ("mkAppM, long", mkAppM ``Nat.succ long), ("mkAppM, none", mkAppM ``Nat.zero #[]), ("mkAppM'", mkAppM' (mkNatLit 5) #[mkNatLit 1, mkConst ``Nat]),
      ("mkAppOptM", mkAppOptM ``Nat.zero #[some (mkNatLit 1), none]), ("mkAppOptM'", mkAppOptM' (mkNatLit 5) #[some (mkNatLit 1), none]),
      ("mkAppOptM, long", mkAppOptM ``Nat.succ (long.map some)), ("mkAppM, a mismatch", mkAppM ``Nat.succ #[mkConst ``Nat])] do
    try logInfo m!"{n}: {← act}" catch e => logInfo m!"{n}: {e.toMessageData}"
example (x y : Nat) (h : x = y) : y = x := by
  run_tac do Tactic.closeMainGoalUsing `t fun _ _ => mkAppM ``Eq.symm #[mkNatLit 1, mkNatLit 2, mkNatLit 3]
