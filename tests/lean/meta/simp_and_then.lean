import Lean
open Lean Meta Simp

/-! Simp.andThen and Simp.dandThen against Lean: simprocs composed from a pass-through first
step and a builtin second step (reduceIte, Nat.reduceSucc), a first step that finishes, and the
rewrite's proof chaining. -/

simproc_decl myIte (ite _ _ _) := Simp.andThen (fun _ => return .continue) reduceIte
example : (if True then 1 else 2) = 1 := by simp only [myIte]

simproc_decl myIteDone (ite _ _ _) := Simp.andThen (fun e => return .done { expr := e }) reduceIte
example : (if True then 1 else 2) = 1 := by
  fail_if_success simp only [myIteDone]
  simp

dsimproc_decl mySucc (Nat.succ _) := Simp.dandThen (fun _ => return .continue) Nat.reduceSucc
example : Nat.succ 2 = 3 := by simp only [mySucc]

dsimproc_decl mySucc2 (Nat.succ _) := Simp.dandThen Nat.reduceSucc (fun _ => return .continue)
example : Nat.succ 2 = 3 := by simp only [mySucc2]
