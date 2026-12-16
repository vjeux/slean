-- spec 014 FR15: under `diagnostics`, a declaration is checked by slean-kernel's reference port,
-- which counts its unfoldings as Lean's kernel counts them (Lean's tests/elab/ack.lean and
-- structuralNamedF.lean), and a rejection is reported as Lean's.
import Lean

def ack : Nat → Nat → Nat
  | 0,   y   => y+1
  | x+1, 0   => ack x 1
  | x+1, y+1 => ack x (ack (x+1) y)
termination_by a b => (a, b)

set_option diagnostics.threshold 50 in
set_option diagnostics true in
theorem ex : ack 3 2 = 29 :=
  by simp [ack]

def fib (n : Nat) :=
  match n with
  | 0 | 1 => 1
  | x+2 => fib x + fib (x+1)
termination_by structural n

set_option diagnostics true in
set_option diagnostics.threshold 10 in
theorem fib_20 : fib 20 = 10946 := rfl

open Lean Meta in
set_option diagnostics true in
set_option diagnostics.threshold 10 in
run_meta do
  let type ← mkEq (← mkAppM ``fib #[mkNatLit 20]) (mkNatLit 10947)
  addDecl (.thmDecl { name := `fib_bad, levelParams := [], type, value := ← mkEqRefl (mkNatLit 10947) })
