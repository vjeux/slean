import Lean
open Lean Elab Command

/-!
Closures that run one another, some hundred thousand deep: each holds the environment that it was made in, and yet a recursion through them goes
as deep as in stock Lean, which ends (`deep recursion was detected`) at 570,000 of one environment and at 150,000 pairs of two on a thread's 1 GiB.
-/

/-- `k` behind `n` closures more. -/
@[noinline] def build (n : Nat) (k : Nat → Nat) : Nat → Nat := match n with
  | 0 => k
  | n + 1 => build n (fun x => k (x + 1) + 1)
@[noinline] def run (n : Nat) (k : Nat → Nat) : Nat := build n k 0
def warm (n : Nat) : Nat := (List.range n).foldl (fun a i => (a + run (i % 9) (fun x => x)) % 1000) 0
#eval warm 5000
#eval run 550000 (fun x => x)

abbrev F := Nat → (Nat → Nat) → Nat → Nat
def theirs : F := build
elab "#mixed " n:num : command => do
  let env ← getEnv
  let b ← match unsafe (env.evalConst F {} ``theirs) with
    | .ok f => pure f
    | .error e => throwError e
  let mut k : Nat → Nat := fun x => x
  for _ in [0:n.getNat] do
    k := b 1 k
    k := build 1 k
  logInfo m!"{k 0}"
#mixed 10
#mixed 120000
