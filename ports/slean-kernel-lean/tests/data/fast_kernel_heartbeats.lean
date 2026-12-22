-- spec 014 FR31: a rejection whose report runs past the scope's heartbeat limit (Lean's kernel's
-- heartbeats: one per `whnf_core`, `infer_type_core` and `is_def_eq_core`) is a deterministic
-- timeout, as Lean's kernel reports it (Lean's tests/elab/kernel_maxheartbeats.lean).
import Lean

def fib : Nat → Nat
  | 0     => 0
  | 1     => 1
  | n + 2 => fib (n + 1) + fib n

set_option maxHeartbeats 500
open Lean Meta

run_meta do
  let type ← mkEq (← mkAppM ``fib #[mkNatLit 10000]) (mkNatLit 100000)
  let value ← mkEqRefl (mkNatLit 100000)
  addDecl <| .thmDecl { name := `fib_big, levelParams := [], type, value }

run_meta do
  let type ← mkEq (← mkAppM ``fib #[mkNatLit 10]) (mkNatLit 56)
  let value ← mkEqRefl (mkNatLit 56)
  addDecl <| .thmDecl { name := `fib_small, levelParams := [], type, value }

-- An inductive block whose check runs past the limit (its field's type reduces `fib 10000`).
def MyFun (α : Type) : Type := if fib 10000 = 0 then α else α

run_meta do
  let t := mkConst `T
  let ctor : Constructor := { name := `T.mk, type := mkForall `f .default (mkApp (mkConst ``MyFun) t) t }
  let ty : InductiveType := { name := `T, type := mkSort Level.one, ctors := [ctor] }
  addDecl (.inductDecl [] 0 [ty] false)
