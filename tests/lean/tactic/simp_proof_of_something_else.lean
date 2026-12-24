import Lean
/-!
spec 027 FR67: `simp` with simprocs whose proof proves something else than their equation. Where a proof is built of it, `mkCongrFun` or
`mkAppM` says so in Lean's words; elsewhere the kernel does.
-/
open Lean Meta Simp
def f (n : Nat) : Nat := n + 1
def F (n : Nat) : Nat → Nat := fun m => n + m
opaque g : Nat → Nat
opaque G : Nat → Nat → Nat
simproc_decl notAProof (f _) := fun _ => return .done { expr := mkNatLit 7, proof? := some (mkConst ``True.intro) }
simproc_decl notAFunctionsProof (F _) := fun _ => return .done { expr := mkConst ``Nat.succ, proof? := some (mkConst ``True.intro) }
example (h : g 7 = 3) : g (f 3) = 3 := by simp only [notAProof]
example (h : g 7 = 3) : G (f 3) (f 4) = 3 := by simp only [notAProof]
example : F 3 4 = 3 := by simp only [notAFunctionsProof]
example : F 3 (f 4) = 3 := by simp only [notAFunctionsProof, notAProof]
example : (fun x : Nat => f x) = id := by simp only [notAProof]
example (p : Prop) : f 3 = 3 → p := by simp only [notAProof]
example : f 3 = 3 := by simp only [notAProof]
example : ∀ x, f x = 3 := by simp only [notAProof]
