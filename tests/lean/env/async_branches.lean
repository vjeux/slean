import Lean
/-!
Environment branches: theorem bodies elaborate in parallel tasks on branches of the environment
(`addConstAsync`, `promiseChecked`); later commands see the constants, their kinds and their
values once checked, and extension state written on a branch merges back.
-/
open Lean Meta Elab Command

theorem t1 : 2 + 2 = 4 := by decide
theorem t2 (n : Nat) : n + 0 = n := by simp
theorem t3 (a b : Nat) : a + b = b + a := Nat.add_comm a b
@[simp] theorem t4 (n : Nat) : n * 1 = n := Nat.mul_one n
theorem t5 (n : Nat) : n * 1 + 0 = n := by simp

def usesT3 (a b : Nat) : a + b = b + a := t3 a b

instance : Inhabited (Fin 3) := ⟨0⟩
noncomputable def pick : Fin 3 := Classical.choice ⟨1⟩

-- Kinds, values and visibility after the branches merged.
run_cmd do
  let env ← getEnv
  for n in [``t1, ``t2, ``t3, ``t4, ``t5, ``usesT3, ``pick] do
    let some c := env.find? n | logInfo m!"{n}: missing"
    logInfo m!"{n}: theorem {c.isTheorem}, has value {c.hasValue}, \
      levels {c.levelParams}, unsafe {c.isUnsafe}, imported {env.isImportedConst n}"

run_meta do
  logInfo m!"simp lemma t4: {(← getSimpTheorems).isLemma (.decl ``t4)}"

-- A nested branch: an auxiliary lemma added inside a theorem body.
theorem t6 : ∀ n : Nat, n ≤ n + 1 := by
  intro n
  have aux : n ≤ n + 1 := Nat.le_succ n
  exact aux

#print axioms t6
#print t3

-- Errors inside a branch stay attached to their theorem.
theorem bad : 1 = 2 := by decide
theorem good : 1 = 1 := rfl
#check good

-- Synchronous elaboration gives the same environment.
set_option Elab.async false in
theorem t7 : 3 + 3 = 6 := by decide
run_cmd do
  let env ← getEnv
  logInfo m!"t7 {env.contains ``t7}, bad {env.contains ``bad}, good {env.contains ``good}"
