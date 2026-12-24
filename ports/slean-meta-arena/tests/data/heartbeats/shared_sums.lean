import Lean
open Lean Meta

/-- `1 + 1`, that plus itself, and so on: 2^n parts, all of them shared. -/
def parts : Nat → Expr
  | 0 => mkRawNatLit 1
  | n + 1 => let e := parts n; mkNatAdd e e

set_option maxHeartbeats 20000
run_meta withLocalDeclD `x (mkConst ``Nat) fun x => do
  for n in [30, 45, 62, 63, 64, 80] do
    let before ← IO.getNumHeartbeats
    let ask := do return s!"{← isDefEq (mkNatAdd x (parts n)) (mkNatAdd x (mkNatLit 7))}"
    let said ← tryCatchRuntimeEx ask fun _ => pure "past the limit"
    let after ← IO.getNumHeartbeats
    IO.setNumHeartbeats before
    IO.println s!"{n}: {if after < before then "the counter went back" else said}"
