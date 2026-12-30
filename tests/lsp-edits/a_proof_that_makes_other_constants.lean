-- lsp-edits: module Asks
-- spec 043 FR36: an edited proof makes other constants than before, or none, as nearly every one does while somebody types it: `f.congr_simp` for an `f` above it, if it's the first that
-- wants that, and lemmas and matchers under its own name. They're on a branch of its own. The commands below are given back all the same, by what they asked their own.
import Lean
open Lean Elab Command

/-- A definition of what's found: a message with it would be a reason of its own. -/
def define (n : Ident) (found : String) : CommandElabM Unit := do
  elabCommand (← `(def $n : String := $(quote found)))
elab "branch_has " x:ident " named " n:ident : command => do
  define n s!"{(← getEnv).containsOnBranch x.getId}"
-- lsp-edits: first version
import Asks
def f (n : Nat) (_h : 0 ≤ n) : Nat := n
def g (n : Nat) (_h : 0 ≤ n) : Nat := n
theorem edited (a b : Nat) (h : a = b) : f (a + 0) (Nat.zero_le _) = f b (Nat.zero_le _) := by
  simp [h]
theorem proves (a b : Nat) (h : a = b) : f (0 + a) (Nat.zero_le _) = f b (Nat.zero_le _) := by
  simp [h]
def holds (a : Nat) : { n : Nat // n = f a (Nat.zero_le _) } := ⟨f (a + 0) (Nat.zero_le _), by simp⟩
theorem other (a b : Nat) (h : a = b) : g (a + 0) (Nat.zero_le _) = g b (Nat.zero_le _) := by
  simp [h]
#print axioms other
branch_has f.congr_simp named on_branch
#print on_branch
#print axioms holds
-- lsp-edits: next version, spliced 7
import Asks
def f (n : Nat) (_h : 0 ≤ n) : Nat := n
def g (n : Nat) (_h : 0 ≤ n) : Nat := n
theorem edited (a b : Nat) (h : a = b) : f (a + 0) (Nat.zero_le _) = f b (Nat.zero_le _) := by
  exact zzz
theorem proves (a b : Nat) (h : a = b) : f (0 + a) (Nat.zero_le _) = f b (Nat.zero_le _) := by
  simp [h]
def holds (a : Nat) : { n : Nat // n = f a (Nat.zero_le _) } := ⟨f (a + 0) (Nat.zero_le _), by simp⟩
theorem other (a b : Nat) (h : a = b) : g (a + 0) (Nat.zero_le _) = g b (Nat.zero_le _) := by
  simp [h]
#print axioms other
branch_has f.congr_simp named on_branch
#print on_branch
#print axioms holds
-- lsp-edits: next version, spliced 7
import Asks
def f (n : Nat) (_h : 0 ≤ n) : Nat := n
def g (n : Nat) (_h : 0 ≤ n) : Nat := n
theorem edited (a b : Nat) (h : a = b) : f (a + 0) (Nat.zero_le _) = f b (Nat.zero_le _) := by
  simp [h]
theorem proves (a b : Nat) (h : a = b) : f (0 + a) (Nat.zero_le _) = f b (Nat.zero_le _) := by
  simp [h]
def holds (a : Nat) : { n : Nat // n = f a (Nat.zero_le _) } := ⟨f (a + 0) (Nat.zero_le _), by simp⟩
theorem other (a b : Nat) (h : a = b) : g (a + 0) (Nat.zero_le _) = g b (Nat.zero_le _) := by
  simp [h]
#print axioms other
branch_has f.congr_simp named on_branch
#print on_branch
#print axioms holds
-- lsp-edits: next version, spliced 7
import Asks
def f (n : Nat) (_h : 0 ≤ n) : Nat := n
def g (n : Nat) (_h : 0 ≤ n) : Nat := n
theorem edited (a b : Nat) (h : a = b) : f (a + 0) (Nat.zero_le _) = f b (Nat.zero_le _) := by
  subst h
  rfl
theorem proves (a b : Nat) (h : a = b) : f (0 + a) (Nat.zero_le _) = f b (Nat.zero_le _) := by
  simp [h]
def holds (a : Nat) : { n : Nat // n = f a (Nat.zero_le _) } := ⟨f (a + 0) (Nat.zero_le _), by simp⟩
theorem other (a b : Nat) (h : a = b) : g (a + 0) (Nat.zero_le _) = g b (Nat.zero_le _) := by
  simp [h]
#print axioms other
branch_has f.congr_simp named on_branch
#print on_branch
#print axioms holds
-- lsp-edits: next version, spliced 7
import Asks
def f (n : Nat) (_h : 0 ≤ n) : Nat := n
def g (n : Nat) (_h : 0 ≤ n) : Nat := n
theorem edited (a b : Nat) (h : a = b) : f (a + 0) (Nat.zero_le _) = f b (Nat.zero_le _) := by
  exact zzz
theorem proves (a b : Nat) (h : a = b) : f (0 + a) (Nat.zero_le _) = f b (Nat.zero_le _) := by
  simp [h]
def holds (a : Nat) : { n : Nat // n = f a (Nat.zero_le _) } := ⟨f (a + 0) (Nat.zero_le _), by simp⟩
theorem other (a b : Nat) (h : a = b) : g (a + 0) (Nat.zero_le _) = g b (Nat.zero_le _) := by
  simp [h]
#print axioms other
branch_has f.congr_simp named on_branch
#print on_branch
#print axioms holds
-- lsp-edits: next version, spliced 7
import Asks
def f (n : Nat) (_h : 0 ≤ n) : Nat := n
def g (n : Nat) (_h : 0 ≤ n) : Nat := n
theorem edited (a b : Nat) (h : a = b) : f (a + 0) (Nat.zero_le _) = f b (Nat.zero_le _) := by
  have e : a + 0 = a := by omega
  simp [h]
theorem proves (a b : Nat) (h : a = b) : f (0 + a) (Nat.zero_le _) = f b (Nat.zero_le _) := by
  simp [h]
def holds (a : Nat) : { n : Nat // n = f a (Nat.zero_le _) } := ⟨f (a + 0) (Nat.zero_le _), by simp⟩
theorem other (a b : Nat) (h : a = b) : g (a + 0) (Nat.zero_le _) = g b (Nat.zero_le _) := by
  simp [h]
#print axioms other
branch_has f.congr_simp named on_branch
#print on_branch
#print axioms holds
-- lsp-edits: next version
import Asks
def f (n : Nat) (_h : 0 ≤ n) : Nat := n
def g (n : Nat) (_h : 0 ≤ n) : Nat := n
theorem edited (a b : Nat) (h : a = b) : f (a + 0) (Nat.zero_le _) = f b (Nat.zero_le _) := by
  match h with
  | rfl => simp
theorem proves (a b : Nat) (h : a = b) : f (0 + a) (Nat.zero_le _) = f b (Nat.zero_le _) := by
  simp [h]
def holds (a : Nat) : { n : Nat // n = f a (Nat.zero_le _) } := ⟨f (a + 0) (Nat.zero_le _), by simp⟩
theorem other (a b : Nat) (h : a = b) : g (a + 0) (Nat.zero_le _) = g b (Nat.zero_le _) := by
  simp [h]
#print axioms other
branch_has f.congr_simp named on_branch
#print on_branch
#print axioms holds
-- lsp-edits: next version
import Asks
def f (n : Nat) (_h : 0 ≤ n) : Nat := n
def g (n : Nat) (_h : 0 ≤ n) : Nat := n
theorem edited (a b : Nat) (h : a = b) : f (a + 0) (Nat.zero_le _) = f b (Nat.zero_le _) := by
  sim
theorem proves (a b : Nat) (h : a = b) : f (0 + a) (Nat.zero_le _) = f b (Nat.zero_le _) := by
  simp [h]
def holds (a : Nat) : { n : Nat // n = f a (Nat.zero_le _) } := ⟨f (a + 0) (Nat.zero_le _), by simp⟩
theorem other (a b : Nat) (h : a = b) : g (a + 0) (Nat.zero_le _) = g b (Nat.zero_le _) := by
  simp [h]
#print axioms other
branch_has f.congr_simp named on_branch
#print on_branch
#print axioms holds
-- lsp-edits: next version
import Asks
def f (n : Nat) (_h : 0 ≤ n) : Nat := n
def g (n : Nat) (_h : 0 ≤ n) : Nat := n
theorem edited (a b : Nat) (h : a = b) : f (a + 0) (Nat.zero_le _) = f b (Nat.zero_le _) := by
  simp [
theorem proves (a b : Nat) (h : a = b) : f (0 + a) (Nat.zero_le _) = f b (Nat.zero_le _) := by
  simp [h]
def holds (a : Nat) : { n : Nat // n = f a (Nat.zero_le _) } := ⟨f (a + 0) (Nat.zero_le _), by simp⟩
theorem other (a b : Nat) (h : a = b) : g (a + 0) (Nat.zero_le _) = g b (Nat.zero_le _) := by
  simp [h]
#print axioms other
branch_has f.congr_simp named on_branch
#print on_branch
#print axioms holds
-- lsp-edits: next version
import Asks
def f (n : Nat) (_h : 0 ≤ n) : Nat := n
def g (n : Nat) (_h : 0 ≤ n) : Nat := n
theorem edited (a b : Nat) (h : a = b) : f (a + 0) (Nat.zero_le _) = f b (Nat.zero_le _) := by
  simp [h
theorem proves (a b : Nat) (h : a = b) : f (0 + a) (Nat.zero_le _) = f b (Nat.zero_le _) := by
  simp [h]
def holds (a : Nat) : { n : Nat // n = f a (Nat.zero_le _) } := ⟨f (a + 0) (Nat.zero_le _), by simp⟩
theorem other (a b : Nat) (h : a = b) : g (a + 0) (Nat.zero_le _) = g b (Nat.zero_le _) := by
  simp [h]
#print axioms other
branch_has f.congr_simp named on_branch
#print on_branch
#print axioms holds
