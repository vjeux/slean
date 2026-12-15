import Lean
open Lean Meta Elab Tactic

/-! Declarations that user code reaches by name, either directly or through Lean's inlining of a
small caller: `Conv.evalArg` (what `conv => lhs`/`rhs` run), `Monotonicity.findMonoThms`, and
`FunInd.Collector.main` (the body of `FunInd.collect`). Each is called from this file's own
code. -/

-- spec 002 FR3: each entry keeps its compiled ABI, so a compiled caller reaches the Rust port.

elab "my_arg " n:num : conv => do
  Lean.Elab.Tactic.Conv.evalArg "my_arg" n.getNat false

elab "my_lhs" : conv => do Lean.Elab.Tactic.Conv.evalLhs (← getRef)

example (a b : Nat) (h : b = a) : (a + 0) + (b * 1) = a + a := by
  conv => lhs; arg 1; rw [Nat.add_zero]
  conv => my_lhs; my_arg 2; rw [Nat.mul_one, h]

example (a : Nat) : (fun x => x + 0) a = a := by
  conv => my_lhs; my_arg 0; ext x; rw [Nat.add_zero]

/-- error: invalid `my_arg` tactic, application has 2 explicit argument(s) but the index is out of bounds -/
#guard_msgs in
example (a b : Nat) : a + b = b + a := by
  conv => my_lhs; my_arg 3

run_meta do
  let e ← Elab.Term.TermElabM.run' do
    let stx ← `(fun (f : Nat → Option Nat) => f 1 >>= fun y => f y)
    let e ← Elab.Term.elabTerm stx none
    instantiateMVars e
  lambdaTelescope e fun _ body => do
    logInfo m!"{← Lean.Meta.Monotonicity.findMonoThms body}"
  logInfo m!"{← Lean.Meta.Monotonicity.findMonoThms (mkNatLit 3)}"

def fib : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => fib n + fib (n + 1)

example (n m : Nat) (h : fib (n + 2) = fib m) : fib n + fib (n + 1) = fib m ∧ fib 3 = 2 := by
  run_tac do
    let some info ← getFunIndInfo? false false ``fib | throwError "no FunIndInfo"
    let calls ← Lean.Meta.FunInd.collect info (← getMainGoal)
    logInfo m!"{calls}"
  exact ⟨by rw [← h]; rfl, rfl⟩
