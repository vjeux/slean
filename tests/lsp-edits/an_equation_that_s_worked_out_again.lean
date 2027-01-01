-- lsp-edits: module WorksOut
-- spec 043 FR42: a proof that runs again below an edit has an equation of a function worked out (`power_sum.eq_1`), on its own branch, as it did before; and proofs below it have done so themselves, each on its own.
-- (Two versions below say no number here, as they do on 4.36: this Lean makes code for a `match`'s splitter as the equations are worked out, so where that proof makes them no more, or again, the commands below run again.)
import Lean
open Lean Elab Command Tactic
/-- (it asks what time it is, so the proof runs again each time) -/
elab "each_time" : tactic => discard IO.monoMsNow
/-- Which of these constants the kernel has, and which the file's own branch. -/
elab "has " ns:ident* : command => do
  let env ← getEnv
  logInfo m!"{ns.map fun n => (n.getId, env.contains n.getId, env.containsOnBranch n.getId)}"
-- lsp-edits: first version
import WorksOut
theorem edited (a b : Nat) (h : a = b) : b = a := by simp [h]
theorem one (a : Nat) : a = a := rfl
def power_sum (a b : Nat) : Nat → Nat
  | 0 => 1
  | n + 1 => a * power_sum a b n + b ^ (n + 1)
theorem between : 1 = 1 := rfl
theorem first (a b : Nat) : power_sum a b 0 = 1 := by each_time; simp [power_sum]
theorem second (a b : Nat) : power_sum a b 1 = a + b := by simp [power_sum]
theorem third (a b : Nat) : power_sum a b 1 = a + b := by rw [second]
has power_sum.eq_1 power_sum.eq_2 power_sum.eq_def
theorem fourth (a b : Nat) : power_sum a b 0 = 1 := by rw [power_sum.eq_1]
theorem fifth (a b n : Nat) : power_sum a b (n + 1) = a * power_sum a b n + b ^ (n + 1) := by rw [power_sum.eq_2]
def uses_it (a b : Nat) : { n : Nat // n = 1 } := ⟨power_sum a b 0, by simp [power_sum]⟩
has power_sum.eq_1 power_sum.eq_2 power_sum.eq_def
theorem sixth (a b : Nat) : power_sum a b 0 = 1 := by simp [power_sum]
theorem last : 1 = 1 := rfl
has power_sum.eq_1 power_sum.eq_2 power_sum.eq_def
#print axioms fourth
-- lsp-edits: next version, spliced 14
import WorksOut
theorem edited (a b : Nat) (h : a = b) : b = a := by omega
theorem one (a : Nat) : a = a := rfl
def power_sum (a b : Nat) : Nat → Nat
  | 0 => 1
  | n + 1 => a * power_sum a b n + b ^ (n + 1)
theorem between : 1 = 1 := rfl
theorem first (a b : Nat) : power_sum a b 0 = 1 := by each_time; simp [power_sum]
theorem second (a b : Nat) : power_sum a b 1 = a + b := by simp [power_sum]
theorem third (a b : Nat) : power_sum a b 1 = a + b := by rw [second]
has power_sum.eq_1 power_sum.eq_2 power_sum.eq_def
theorem fourth (a b : Nat) : power_sum a b 0 = 1 := by rw [power_sum.eq_1]
theorem fifth (a b n : Nat) : power_sum a b (n + 1) = a * power_sum a b n + b ^ (n + 1) := by rw [power_sum.eq_2]
def uses_it (a b : Nat) : { n : Nat // n = 1 } := ⟨power_sum a b 0, by simp [power_sum]⟩
has power_sum.eq_1 power_sum.eq_2 power_sum.eq_def
theorem sixth (a b : Nat) : power_sum a b 0 = 1 := by simp [power_sum]
theorem last : 1 = 1 := rfl
has power_sum.eq_1 power_sum.eq_2 power_sum.eq_def
#print axioms fourth
-- lsp-edits: next version, spliced 14
import WorksOut
theorem edited (a b : Nat) (h : a = b) : b = a := by exact h.symm
theorem one (a : Nat) : a = a := rfl
def power_sum (a b : Nat) : Nat → Nat
  | 0 => 1
  | n + 1 => a * power_sum a b n + b ^ (n + 1)
theorem between : 1 = 1 := rfl
theorem first (a b : Nat) : power_sum a b 0 = 1 := by each_time; simp [power_sum]
theorem second (a b : Nat) : power_sum a b 1 = a + b := by simp [power_sum]
theorem third (a b : Nat) : power_sum a b 1 = a + b := by rw [second]
has power_sum.eq_1 power_sum.eq_2 power_sum.eq_def
theorem fourth (a b : Nat) : power_sum a b 0 = 1 := by rw [power_sum.eq_1]
theorem fifth (a b n : Nat) : power_sum a b (n + 1) = a * power_sum a b n + b ^ (n + 1) := by rw [power_sum.eq_2]
def uses_it (a b : Nat) : { n : Nat // n = 1 } := ⟨power_sum a b 0, by simp [power_sum]⟩
has power_sum.eq_1 power_sum.eq_2 power_sum.eq_def
theorem sixth (a b : Nat) : power_sum a b 0 = 1 := by simp [power_sum]
theorem last : 1 = 1 := rfl
has power_sum.eq_1 power_sum.eq_2 power_sum.eq_def
#print axioms fourth
-- lsp-edits: next version, spliced 11
import WorksOut
theorem edited (a b : Nat) (h : a = b) : b = a := by simp [h]


theorem one (a : Nat) : a = a := rfl
def power_sum (a b : Nat) : Nat → Nat
  | 0 => 1
  | n + 1 => a * power_sum a b n + b ^ (n + 1)
theorem between : 1 = 1 := rfl
theorem first (a b : Nat) : power_sum a b 0 = 1 := by each_time; simp [power_sum]
theorem second (a b : Nat) : power_sum a b 1 = a + b := by simp [power_sum]
theorem third (a b : Nat) : power_sum a b 1 = a + b := by rw [second]
has power_sum.eq_1 power_sum.eq_2 power_sum.eq_def
theorem fourth (a b : Nat) : power_sum a b 0 = 1 := by rw [power_sum.eq_1]
theorem fifth (a b n : Nat) : power_sum a b (n + 1) = a * power_sum a b n + b ^ (n + 1) := by rw [power_sum.eq_2]
def uses_it (a b : Nat) : { n : Nat // n = 1 } := ⟨power_sum a b 0, by simp [power_sum]⟩
has power_sum.eq_1 power_sum.eq_2 power_sum.eq_def
theorem sixth (a b : Nat) : power_sum a b 0 = 1 := by simp [power_sum]
theorem last : 1 = 1 := rfl
has power_sum.eq_1 power_sum.eq_2 power_sum.eq_def
#print axioms fourth
-- lsp-edits: next version, spliced 11
import WorksOut
theorem edited (a b : Nat) (h : a = b) : b = a := by omega
theorem one (a : Nat) : a = a := rfl
def power_sum (a b : Nat) : Nat → Nat
  | 0 => 1
  | n + 1 => a * power_sum a b n + b ^ (n + 1)
theorem between : 1 = 1 := rfl
theorem first (a b : Nat) : power_sum a b 0 = 1 := by each_time; simp [power_sum]
theorem second (a b : Nat) : power_sum a b 1 = a + b := by simp [power_sum]
theorem third (a b : Nat) : power_sum a b 1 = a + b := by rw [second]
has power_sum.eq_1 power_sum.eq_2 power_sum.eq_def
theorem fourth (a b : Nat) : power_sum a b 0 = 1 := by rw [power_sum.eq_1]
theorem fifth (a b n : Nat) : power_sum a b (n + 1) = a * power_sum a b n + b ^ (n + 1) := by rw [power_sum.eq_2]
def uses_it (a b : Nat) : { n : Nat // n = 1 } := ⟨power_sum a b 0, by simp [power_sum]⟩
has power_sum.eq_1 power_sum.eq_2 power_sum.eq_def
theorem sixth (a b : Nat) : power_sum a b 0 = 1 := by simp [power_sum]
theorem last : 1 = 1 := rfl
has power_sum.eq_1 power_sum.eq_2 power_sum.eq_def
#print axioms fourth
-- lsp-edits: next version
import WorksOut
theorem edited (a b : Nat) (h : a = b) : b = a := by omega
theorem one (a : Nat) : a = a := rfl
def power_sum (a b : Nat) : Nat → Nat
  | 0 => 1
  | n + 1 => a * power_sum a b n + b ^ (n + 1)
theorem between : 1 = 1 := rfl
theorem first (a b : Nat) : power_sum a b 0 = 1 := by each_time; rfl
theorem second (a b : Nat) : power_sum a b 1 = a + b := by simp [power_sum]
theorem third (a b : Nat) : power_sum a b 1 = a + b := by rw [second]
has power_sum.eq_1 power_sum.eq_2 power_sum.eq_def
theorem fourth (a b : Nat) : power_sum a b 0 = 1 := by rw [power_sum.eq_1]
theorem fifth (a b n : Nat) : power_sum a b (n + 1) = a * power_sum a b n + b ^ (n + 1) := by rw [power_sum.eq_2]
def uses_it (a b : Nat) : { n : Nat // n = 1 } := ⟨power_sum a b 0, by simp [power_sum]⟩
has power_sum.eq_1 power_sum.eq_2 power_sum.eq_def
theorem sixth (a b : Nat) : power_sum a b 0 = 1 := by simp [power_sum]
theorem last : 1 = 1 := rfl
has power_sum.eq_1 power_sum.eq_2 power_sum.eq_def
#print axioms fourth
-- lsp-edits: next version, spliced 15
import WorksOut
theorem edited (a b : Nat) (h : a = b) : b = a := by simp [h]
theorem one (a : Nat) : a = a := rfl
def power_sum (a b : Nat) : Nat → Nat
  | 0 => 1
  | n + 1 => a * power_sum a b n + b ^ (n + 1)
theorem between : 1 = 1 := rfl
theorem first (a b : Nat) : power_sum a b 0 = 1 := by each_time; rfl
theorem second (a b : Nat) : power_sum a b 1 = a + b := by simp [power_sum]
theorem third (a b : Nat) : power_sum a b 1 = a + b := by rw [second]
has power_sum.eq_1 power_sum.eq_2 power_sum.eq_def
theorem fourth (a b : Nat) : power_sum a b 0 = 1 := by rw [power_sum.eq_1]
theorem fifth (a b n : Nat) : power_sum a b (n + 1) = a * power_sum a b n + b ^ (n + 1) := by rw [power_sum.eq_2]
def uses_it (a b : Nat) : { n : Nat // n = 1 } := ⟨power_sum a b 0, by simp [power_sum]⟩
has power_sum.eq_1 power_sum.eq_2 power_sum.eq_def
theorem sixth (a b : Nat) : power_sum a b 0 = 1 := by simp [power_sum]
theorem last : 1 = 1 := rfl
has power_sum.eq_1 power_sum.eq_2 power_sum.eq_def
#print axioms fourth
-- lsp-edits: next version
import WorksOut
theorem edited (a b : Nat) (h : a = b) : b = a := by simp [h]
theorem one (a : Nat) : a = a := rfl
def power_sum (a b : Nat) : Nat → Nat
  | 0 => 1
  | n + 1 => a * power_sum a b n + b ^ (n + 1)
theorem between : 1 = 1 := rfl
theorem first (a b : Nat) : power_sum a b 0 = 1 := by each_time; simp [power_sum]
theorem second (a b : Nat) : power_sum a b 1 = a + b := by simp [power_sum]
theorem third (a b : Nat) : power_sum a b 1 = a + b := by rw [second]
has power_sum.eq_1 power_sum.eq_2 power_sum.eq_def
theorem fourth (a b : Nat) : power_sum a b 0 = 1 := by rw [power_sum.eq_1]
theorem fifth (a b n : Nat) : power_sum a b (n + 1) = a * power_sum a b n + b ^ (n + 1) := by rw [power_sum.eq_2]
def uses_it (a b : Nat) : { n : Nat // n = 1 } := ⟨power_sum a b 0, by simp [power_sum]⟩
has power_sum.eq_1 power_sum.eq_2 power_sum.eq_def
theorem sixth (a b : Nat) : power_sum a b 0 = 1 := by simp [power_sum]
theorem last : 1 = 1 := rfl
has power_sum.eq_1 power_sum.eq_2 power_sum.eq_def
#print axioms fourth
-- lsp-edits: next version, spliced 14
import WorksOut
theorem edited (a b : Nat) (h : a = b) : b = a := by omega
theorem one (a : Nat) : a = a := rfl
def power_sum (a b : Nat) : Nat → Nat
  | 0 => 1
  | n + 1 => a * power_sum a b n + b ^ (n + 1)
theorem between : 1 = 1 := rfl
theorem first (a b : Nat) : power_sum a b 0 = 1 := by each_time; simp [power_sum]
theorem second (a b : Nat) : power_sum a b 1 = a + b := by simp [power_sum]
theorem third (a b : Nat) : power_sum a b 1 = a + b := by rw [second]
has power_sum.eq_1 power_sum.eq_2 power_sum.eq_def
theorem fourth (a b : Nat) : power_sum a b 0 = 1 := by rw [power_sum.eq_1]
theorem fifth (a b n : Nat) : power_sum a b (n + 1) = a * power_sum a b n + b ^ (n + 1) := by rw [power_sum.eq_2]
def uses_it (a b : Nat) : { n : Nat // n = 1 } := ⟨power_sum a b 0, by simp [power_sum]⟩
has power_sum.eq_1 power_sum.eq_2 power_sum.eq_def
theorem sixth (a b : Nat) : power_sum a b 0 = 1 := by simp [power_sum]
theorem last : 1 = 1 := rfl
has power_sum.eq_1 power_sum.eq_2 power_sum.eq_def
#print axioms fourth
