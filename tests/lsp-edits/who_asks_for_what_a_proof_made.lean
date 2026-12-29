-- lsp-edits: module Asks
-- spec 043 FR36: an edited proof makes other constants than before, or none, as nearly every one does while somebody types it: `f.congr_simp` for an `f` above it, if it's the first that
-- wants that, and lemmas and matchers under its own name. They're on a branch of its own. The commands below are given back all the same,
-- but those that asked the kernel's environment for one of these, or went through all: each of these defines what it finds.
-- (Those that were given back below the first edit have their own branches as they were before it: with an earlier version of `edited` above them, and with what that one's proof made.)
import Lean
open Lean Elab Command

/-- A definition of what's found: a message with it would be a reason of its own. -/
def define (n : Ident) (found : String) : CommandElabM Unit := do
  elabCommand (← `(def $n : String := $(quote found)))
elab "branch_has " x:ident " named " n:ident : command => do
  define n s!"{(← getEnv).containsOnBranch x.getId}"
elab "kernel_has " x:ident " named " n:ident : command => do
  define n s!"{(← getEnv).checked.get.find? x.getId |>.isSome}"
elab "has " x:ident " named " n:ident : command => do
  define n s!"{(← getEnv).contains x.getId}, {(← getEnv).contains (skipRealize := false) x.getId}"
elab "all_constants " x:ident " named " n:ident : command => do
  let all := (← getEnv).constants.map₂.foldl (init := #[]) fun all c _ => if x.getId.isPrefixOf c then all.push c else all
  define n s!"{all.qsort Name.lt}"
/-- The modules in the list that Lean's `extraModUses` is, whose name is private, as the kernel's environment has it. -/
elab "module_uses " n:ident : command => do
  let some ext := (← persistentEnvExtensionsRef.get).find? (·.name.toString.endsWith "Lean.extraModUses") | return
  let state := ext.toEnvExtension.getState (asyncMode := .sync) (← getEnv)
  let uses := unsafe (unsafeCast state.state : List ExtraModUse × NonScalar).1
  define n s!"{(uses.toArray.map (·.module)).qsort Name.lt |>.toList.eraseReps}"
-- lsp-edits: first version
import Asks
def f (n : Nat) (_h : 0 ≤ n) : Nat := n
theorem edited (a b : Nat) (h : a = b) : f (a + 0) (Nat.zero_le _) = f b (Nat.zero_le _) := by
  simp [h]
theorem between : 1 + 1 = 2 := by decide
has f.congr_simp named before
kernel_has f.congr_simp named kernel_before
all_constants f named all_before
module_uses uses_before
theorem proves (a b : Nat) (h : a = b) : f (0 + a) (Nat.zero_le _) = f b (Nat.zero_le _) := by
  simp [h]
has f.congr_simp named behind
kernel_has f.congr_simp named kernel_behind
all_constants f named all_behind
module_uses uses_behind
branch_has f.congr_simp named on_branch
#eval (before, kernel_before, all_before, uses_before, behind, kernel_behind, all_behind, uses_behind, on_branch)
-- lsp-edits: next version
import Asks
def f (n : Nat) (_h : 0 ≤ n) : Nat := n
theorem edited (a b : Nat) (h : a = b) : f (a + 0) (Nat.zero_le _) = f b (Nat.zero_le _) := by
  have _e : 1 = 1 := rfl
  simp [h]
theorem between : 1 + 1 = 2 := by decide
has f.congr_simp named before
kernel_has f.congr_simp named kernel_before
all_constants f named all_before
module_uses uses_before
theorem proves (a b : Nat) (h : a = b) : f (0 + a) (Nat.zero_le _) = f b (Nat.zero_le _) := by
  simp [h]
has f.congr_simp named behind
kernel_has f.congr_simp named kernel_behind
all_constants f named all_behind
module_uses uses_behind
branch_has f.congr_simp named on_branch
#eval (before, kernel_before, all_before, uses_before, behind, kernel_behind, all_behind, uses_behind, on_branch)
-- lsp-edits: next version
import Asks
def f (n : Nat) (_h : 0 ≤ n) : Nat := n
theorem edited (a b : Nat) (h : a = b) : f (a + 0) (Nat.zero_le _) = f b (Nat.zero_le _) := by
  exact zzz
theorem between : 1 + 1 = 2 := by decide
has f.congr_simp named before
kernel_has f.congr_simp named kernel_before
all_constants f named all_before
module_uses uses_before
theorem proves (a b : Nat) (h : a = b) : f (0 + a) (Nat.zero_le _) = f b (Nat.zero_le _) := by
  simp [h]
has f.congr_simp named behind
kernel_has f.congr_simp named kernel_behind
all_constants f named all_behind
module_uses uses_behind
branch_has f.congr_simp named on_branch
#eval (before, kernel_before, all_before, uses_before, behind, kernel_behind, all_behind, uses_behind, on_branch)
-- lsp-edits: next version
import Asks
def f (n : Nat) (_h : 0 ≤ n) : Nat := n
theorem edited (a b : Nat) (h : a = b) : f (a + 0) (Nat.zero_le _) = f b (Nat.zero_le _) := by
  match h with
  | rfl => simp
theorem between : 1 + 1 = 2 := by decide
has f.congr_simp named before
kernel_has f.congr_simp named kernel_before
all_constants f named all_before
module_uses uses_before
theorem proves (a b : Nat) (h : a = b) : f (0 + a) (Nat.zero_le _) = f b (Nat.zero_le _) := by
  simp [h]
has f.congr_simp named behind
kernel_has f.congr_simp named kernel_behind
all_constants f named all_behind
module_uses uses_behind
branch_has f.congr_simp named on_branch
#eval (before, kernel_before, all_before, uses_before, behind, kernel_behind, all_behind, uses_behind, on_branch)
-- lsp-edits: next version
import Asks
def f (n : Nat) (_h : 0 ≤ n) : Nat := n
theorem edited (a b : Nat) (h : a = b) : f (a + 0) (Nat.zero_le _) = f b (Nat.zero_le _) := by
  sim
theorem between : 1 + 1 = 2 := by decide
has f.congr_simp named before
kernel_has f.congr_simp named kernel_before
all_constants f named all_before
module_uses uses_before
theorem proves (a b : Nat) (h : a = b) : f (0 + a) (Nat.zero_le _) = f b (Nat.zero_le _) := by
  simp [h]
has f.congr_simp named behind
kernel_has f.congr_simp named kernel_behind
all_constants f named all_behind
module_uses uses_behind
branch_has f.congr_simp named on_branch
#eval (before, kernel_before, all_before, uses_before, behind, kernel_behind, all_behind, uses_behind, on_branch)
-- lsp-edits: next version
import Asks
def f (n : Nat) (_h : 0 ≤ n) : Nat := n
theorem edited (a b : Nat) (h : a = b) : f (a + 0) (Nat.zero_le _) = f b (Nat.zero_le _) := by
  subst h
  rfl
theorem between : 1 + 1 = 2 := by decide
has f.congr_simp named before
kernel_has f.congr_simp named kernel_before
all_constants f named all_before
module_uses uses_before
theorem proves (a b : Nat) (h : a = b) : f (0 + a) (Nat.zero_le _) = f b (Nat.zero_le _) := by
  simp [h]
has f.congr_simp named behind
kernel_has f.congr_simp named kernel_behind
all_constants f named all_behind
module_uses uses_behind
branch_has f.congr_simp named on_branch
#eval (before, kernel_before, all_before, uses_before, behind, kernel_behind, all_behind, uses_behind, on_branch)
-- lsp-edits: next version
import Asks
def f (n : Nat) (_h : 0 ≤ n) : Nat := n
theorem edited (a b : Nat) (h : a = b) : f (a + 0) (Nat.zero_le _) = f b (Nat.zero_le _) := by
  simp [h]
theorem between : 1 + 1 = 2 := by decide
has f.congr_simp named before
kernel_has f.congr_simp named kernel_before
all_constants f named all_before
module_uses uses_before
theorem proves (a b : Nat) (h : a = b) : f (0 + a) (Nat.zero_le _) = f b (Nat.zero_le _) := by
  simp [h]
has f.congr_simp named behind
kernel_has f.congr_simp named kernel_behind
all_constants f named all_behind
module_uses uses_behind
branch_has f.congr_simp named on_branch
#eval (before, kernel_before, all_before, uses_before, behind, kernel_behind, all_behind, uses_behind, on_branch)
