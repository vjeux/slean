-- lsp-edits: module Linted
import Lean
open Lean Elab Command

/-- How often each declaration was linted. -/
initialize linted : IO.Ref (NameMap Nat) ← IO.mkRef {}

/-- The declarations looked up so far, as a cache has them. -/
initialize seen : IO.Ref NameSet ← IO.mkRef {}

/-- The name `stx` declares. -/
def declared (stx : Syntax) : Option Syntax := (stx.find? (·.isOfKind ``Parser.Command.declId)).map (·[0])

initialize addLinter { run := fun stx => do
  let some id := declared stx | return
  let n := id.getId
  linted.modify fun m => m.insert n (m.getD n 0 + 1)
  logInfoAt id m!"{n}: linted {(← linted.get).getD n 0} times" }

initialize addLinter { run := fun stx => do
  let some id := declared stx | return
  unless (← seen.get).contains id.getId do
    seen.modify (·.insert id.getId)
    logInfoAt id m!"{id.getId}: looked up" }

/-- A reference that a command makes and leaves in the environment for others. -/
initialize box : EnvExtension (Option (IO.Ref Nat)) ← registerEnvExtension (pure none)

elab "make_box" : command => do
  let r ← IO.mkRef 0
  modifyEnv (box.setState · (some r))

elab "make_box_on_a_task" : command => do
  let r ← IO.ofExcept (← IO.asTask (IO.mkRef 0)).get
  modifyEnv (box.setState · (some r))

elab "count_up" : command => do
  let some r := box.getState (← getEnv) | throwError "no box"
  r.modify (· + 1)
  logInfo m!"count {← r.get}"

/-- All that was linted, once the linters of the commands before are done. -/
elab "total" : command => do
  IO.sleep 500
  logInfo m!"linted in all {(← linted.get).foldl (fun s _ n => s + n) 0}"
-- lsp-edits: first version
import Linted
-- spec 043 FR21: a linter's message shows how often it ran on a declaration, another speaks of a declaration the first
-- time only. Lean runs them again after every edit above the declaration; slean gives the declaration back, and they
-- run again as well.
-- lsp-edits: after the same edits

theorem edited (a : Nat) (h : a = 1) : 1 = a := by simp [h]

theorem later (a b : Nat) : a + b = b + a := by omega

def value : Nat := 5

theorem last (n : Nat) : value + n = n + 5 := by simp [value, Nat.add_comm]
-- lsp-edits: next version, spliced
import Linted
-- spec 043 FR21: a linter's message shows how often it ran on a declaration, another speaks of a declaration the first
-- time only. Lean runs them again after every edit above the declaration; slean gives the declaration back, and they
-- run again as well.
-- lsp-edits: after the same edits

theorem edited (a : Nat) (h : a = 1) : 1 = a := by (simp [h])

theorem later (a b : Nat) : a + b = b + a := by omega

def value : Nat := 5

theorem last (n : Nat) : value + n = n + 5 := by simp [value, Nat.add_comm]
-- lsp-edits: next version, spliced
import Linted
-- spec 043 FR21: a linter's message shows how often it ran on a declaration, another speaks of a declaration the first
-- time only. Lean runs them again after every edit above the declaration; slean gives the declaration back, and they
-- run again as well.
-- lsp-edits: after the same edits

theorem edited (a : Nat) (h : a = 1) : 1 = a := by
  simp [h]

theorem later (a b : Nat) : a + b = b + a := by omega

def value : Nat := 5

theorem last (n : Nat) : value + n = n + 5 := by simp [value, Nat.add_comm]
-- lsp-edits: next version, spliced
import Linted
-- spec 043 FR21: a linter's message shows how often it ran on a declaration, another speaks of a declaration the first
-- time only. Lean runs them again after every edit above the declaration; slean gives the declaration back, and they
-- run again as well.
-- lsp-edits: after the same edits

theorem edited (a : Nat) (h : a = 1) : 1 = a := by
  simp [h]

theorem later (a b : Nat) : a + b = b + a := by (omega)

def value : Nat := 5

theorem last (n : Nat) : value + n = n + 5 := by simp [value, Nat.add_comm]
-- lsp-edits: next version, spliced
import Linted
-- spec 043 FR21: a linter's message shows how often it ran on a declaration, another speaks of a declaration the first
-- time only. Lean runs them again after every edit above the declaration; slean gives the declaration back, and they
-- run again as well.
-- lsp-edits: after the same edits

theorem edited (a : Nat) (h : a = 1) : 1 = a := by simp [h]

theorem later (a b : Nat) : a + b = b + a := by omega

def value : Nat := 5

theorem last (n : Nat) : value + n = n + 5 := by simp [value, Nat.add_comm]
