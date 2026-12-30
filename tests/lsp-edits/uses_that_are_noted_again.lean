-- lsp-edits: module Notes
-- spec 043 FR36: the modules that a file uses. Where something is worked out for a constant, or a tactic works aside as Aesop does, the uses that are noted there
-- come into the kernel's list by `replayConsts`: those that it has already, once more, and the others not at all. So a command that has something worked out runs
-- again if one of these uses is noted above it now, or isn't any more, by a proof or by the file's own branch; `own.eq_def` uses a simproc of `split`.
import Lean
open Lean Elab Command Term Meta Tactic
elab "note " x:(ident)? : command => liftTermElabM do
  if let some x := x then recordExtraModUse x.getId (isMeta := false)
elab "aside " t:tactic : tactic => do
  let before ← getEnv
  evalTactic t
  setEnv (← before.replayConsts before (← getEnv) (skipExisting := true))
/-- The modules in use, as the kernel's environment has them and as the file's branch has them. -/
elab "all_uses" : command => do
  let some ext := (← persistentEnvExtensionsRef.get).find? (·.name.toString.endsWith "Lean.extraModUses") | return
  let all (mode : EnvExtension.AsyncMode) : CommandElabM (List Name) := do
    let state := ext.toEnvExtension.getState (asyncMode := mode) (← getEnv)
    return (unsafe (unsafeCast state.state : List ExtraModUse × NonScalar).1).reverse.map (·.module)
  logInfo m!"{← all .sync}\n{← all .local}"
-- lsp-edits: first version
import Notes
def own (a : Nat) : List Nat → List Nat
  | [] => [a]
  | b :: l => if a ≤ b then a :: b :: l else b :: own a l
note
theorem a : 1 + 1 = 2 := rfl
theorem b (n : Nat) : n + 0 = n := by aside simp
theorem c : True := by have := @own.eq_def; trivial
theorem d (n : Nat) : n + 0 = n := by simp
theorem e (n : Nat) : n + 0 = n := by aside simp
def f : { n : Nat // n + 0 = n } := ⟨0, by simp⟩
theorem g (n : Nat) : n + 0 = n := by aside simp
theorem h : 2 + 2 = 4 := rfl
all_uses
-- lsp-edits: next version
import Notes
def own (a : Nat) : List Nat → List Nat
  | [] => [a]
  | b :: l => if a ≤ b then a :: b :: l else b :: own a l
note Lean.Meta.Tactic.SplitIf
theorem a : 1 + 1 = 2 := rfl
theorem b (n : Nat) : n + 0 = n := by aside simp
theorem c : True := by have := @own.eq_def; trivial
theorem d (n : Nat) : n + 0 = n := by simp
theorem e (n : Nat) : n + 0 = n := by aside simp
def f : { n : Nat // n + 0 = n } := ⟨0, by simp⟩
theorem g (n : Nat) : n + 0 = n := by aside simp
theorem h : 2 + 2 = 4 := rfl
all_uses
-- lsp-edits: next version
import Notes
def own (a : Nat) : List Nat → List Nat
  | [] => [a]
  | b :: l => if a ≤ b then a :: b :: l else b :: own a l
note
theorem a : 1 + 1 = 2 := rfl
theorem b (n : Nat) : n + 0 = n := by aside simp
theorem c : True := by have := @own.eq_def; trivial
theorem d (n : Nat) : n + 0 = n := by simp
theorem e (n : Nat) : n + 0 = n := by aside simp
def f : { n : Nat // n + 0 = n } := ⟨0, by simp⟩
theorem g (n : Nat) : n + 0 = n := by aside simp
theorem h : 2 + 2 = 4 := rfl
all_uses
-- lsp-edits: next version
import Notes
def own (a : Nat) : List Nat → List Nat
  | [] => [a]
  | b :: l => if a ≤ b then a :: b :: l else b :: own a l
note Init.Core
theorem a : 1 + 1 = 2 := rfl
theorem b (n : Nat) : n + 0 = n := by aside simp
theorem c : True := by have := @own.eq_def; trivial
theorem d (n : Nat) : n + 0 = n := by simp
theorem e (n : Nat) : n + 0 = n := by aside simp
def f : { n : Nat // n + 0 = n } := ⟨0, by simp⟩
theorem g (n : Nat) : n + 0 = n := by aside simp
theorem h : 2 + 2 = 4 := rfl
all_uses
-- lsp-edits: next version
import Notes
def own (a : Nat) : List Nat → List Nat
  | [] => [a]
  | b :: l => if a ≤ b then a :: b :: l else b :: own a l
note Init.Try
theorem a : 1 + 1 = 2 := rfl
theorem b (n : Nat) : n + 0 = n := by aside simp
theorem c : True := by have := @own.eq_def; trivial
theorem d (n : Nat) : n + 0 = n := by simp
theorem e (n : Nat) : n + 0 = n := by aside simp
def f : { n : Nat // n + 0 = n } := ⟨0, by simp⟩
theorem g (n : Nat) : n + 0 = n := by aside simp
theorem h : 2 + 2 = 4 := rfl
all_uses
-- lsp-edits: next version
import Notes
def own (a : Nat) : List Nat → List Nat
  | [] => [a]
  | b :: l => if a ≤ b then a :: b :: l else b :: own a l
theorem s (n : Nat) : n + 0 = n := by simp
theorem a : 1 + 1 = 2 := rfl
theorem b (n : Nat) : n + 0 = n := by aside simp
theorem c : True := by have := @own.eq_def; trivial
theorem d (n : Nat) : n + 0 = n := by simp
theorem e (n : Nat) : n + 0 = n := by aside simp
def f : { n : Nat // n + 0 = n } := ⟨0, by simp⟩
theorem g (n : Nat) : n + 0 = n := by aside simp
theorem h : 2 + 2 = 4 := rfl
all_uses
-- lsp-edits: next version
import Notes
def own (a : Nat) : List Nat → List Nat
  | [] => [a]
  | b :: l => if a ≤ b then a :: b :: l else b :: own a l
theorem s (n : Nat) : n + 0 = n := rfl
theorem a : 1 + 1 = 2 := rfl
theorem b (n : Nat) : n + 0 = n := by aside simp
theorem c : True := by have := @own.eq_def; trivial
theorem d (n : Nat) : n + 0 = n := by simp
theorem e (n : Nat) : n + 0 = n := by aside simp
def f : { n : Nat // n + 0 = n } := ⟨0, by simp⟩
theorem g (n : Nat) : n + 0 = n := by aside simp
theorem h : 2 + 2 = 4 := rfl
all_uses
-- lsp-edits: next version
import Notes
def own (a : Nat) : List Nat → List Nat
  | [] => [a]
  | b :: l => if a ≤ b then a :: b :: l else b :: own a l
theorem s (n : Nat) : (if n = n then 1 else 2) = 1 := by split <;> trivial
theorem a : 1 + 1 = 2 := rfl
theorem b (n : Nat) : n + 0 = n := by aside simp
theorem c : True := by have := @own.eq_def; trivial
theorem d (n : Nat) : n + 0 = n := by simp
theorem e (n : Nat) : n + 0 = n := by aside simp
def f : { n : Nat // n + 0 = n } := ⟨0, by simp⟩
theorem g (n : Nat) : n + 0 = n := by aside simp
theorem h : 2 + 2 = 4 := rfl
all_uses
-- lsp-edits: next version
import Notes
def own (a : Nat) : List Nat → List Nat
  | [] => [a]
  | b :: l => if a ≤ b then a :: b :: l else b :: own a l
theorem s (n : Nat) : (if n = n then 1 else 2) = 1 := if_pos rfl
theorem a : 1 + 1 = 2 := rfl
theorem b (n : Nat) : n + 0 = n := by aside simp
theorem c : True := by have := @own.eq_def; trivial
theorem d (n : Nat) : n + 0 = n := by simp
theorem e (n : Nat) : n + 0 = n := by aside simp
def f : { n : Nat // n + 0 = n } := ⟨0, by simp⟩
theorem g (n : Nat) : n + 0 = n := by aside simp
theorem h : 2 + 2 = 4 := rfl
all_uses
-- lsp-edits: next version
import Notes
def own (a : Nat) : List Nat → List Nat
  | [] => [a]
  | b :: l => if a ≤ b then a :: b :: l else b :: own a l
def s (n : Nat) : { x : Nat // (if n = n then 1 else 2) = 1 } := ⟨0, by split <;> trivial⟩
theorem a : 1 + 1 = 2 := rfl
theorem b (n : Nat) : n + 0 = n := by aside simp
theorem c : True := by have := @own.eq_def; trivial
theorem d (n : Nat) : n + 0 = n := by simp
theorem e (n : Nat) : n + 0 = n := by aside simp
def f : { n : Nat // n + 0 = n } := ⟨0, by simp⟩
theorem g (n : Nat) : n + 0 = n := by aside simp
theorem h : 2 + 2 = 4 := rfl
all_uses
