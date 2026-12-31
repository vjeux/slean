import Lean
open Lean Meta Simp
simproc twoIsTwo (2 + 2) := fun e => return .done { expr := mkNatLit 4, proof? := some (← mkEqRefl e) }
example (x : Nat) (h : x = 4) : x = 2 + 2 := by simp [h]
