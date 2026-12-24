module
public meta import Lean
import Lean.Data.RArray
import all Lean.Data.RArray
open Lean

/-! spec 002 FR35: `RArray.ofFn.go` splits a range between any two numbers, and asks the function for each number in it. -/

def shape : RArray Nat → String
  | .leaf n => s!"{n}"
  | .branch m a b => s!"({shape a} {m} {shape b})"

def between (lo n : Nat) (h : 0 < n) : RArray Nat := RArray.ofFn.go (n := lo + n) (fun i => i.val) lo (lo + n) (by omega) (Nat.le_refl _)

run_cmd do
  for lo in [0, 1, 2 ^ 32 - 2, 2 ^ 62, 2 ^ 63 - 3, 2 ^ 63 - 1, 2 ^ 63, 2 ^ 64 - 3, 2 ^ 64 - 2, 2 ^ 64 - 1, 2 ^ 64, 2 ^ 64 + 1, 10 ^ 30] do
    IO.println (" ".intercalate ((List.range 6).map fun n => shape (between lo (n + 1) (by omega))))
#eval IO.println (shape (RArray.ofFn (n := 5) (·.val * 2) (by decide)))
