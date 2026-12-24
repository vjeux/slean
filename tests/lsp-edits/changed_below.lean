-- lsp-edits: module Keeping
import Lean
import Std.Sync
open Lean Elab Command

/-- What a command leaves in the environment, and others below it change. -/
initialize keptPromise : EnvExtension (Option (IO.Promise Nat)) ← registerEnvExtension (pure none)
initialize keptToken : EnvExtension (Option IO.CancelToken) ← registerEnvExtension (pure none)
initialize keptTask : EnvExtension (Option (Task Unit)) ← registerEnvExtension (pure none)
initialize keptMutex : EnvExtension (Option Std.BaseMutex) ← registerEnvExtension (pure none)
initialize keptRecMutex : EnvExtension (Option Std.BaseRecursiveMutex) ← registerEnvExtension (pure none)
initialize keptSharedMutex : EnvExtension (Option Std.BaseSharedMutex) ← registerEnvExtension (pure none)
initialize keptCondvar : EnvExtension (Option (Std.Condvar × Task Unit)) ← registerEnvExtension (pure none)
initialize keptSolver : EnvExtension (Option Cadical.Internal.Solver) ← registerEnvExtension (pure none)

def keep (ext : EnvExtension (Option α)) (new : BaseIO α) : CommandElabM Unit := do
  let it ← new
  modifyEnv (ext.setState · (some it))

/-- Runs until it's canceled, for three seconds at most. -/
def untilCanceled : BaseIO Unit := do
  for _ in [0:300] do
    if ← IO.checkCanceled then return
    IO.sleep 10

def waiting : BaseIO (Std.Condvar × Task Unit) := do
  let (c, m) := (← Std.Condvar.new, ← Std.BaseMutex.new)
  let t ← BaseIO.asTask (prio := .dedicated) do m.lock; c.wait m; m.unlock
  return (c, t)

def keepPromise := keep keptPromise IO.Promise.new
def keepToken := keep keptToken IO.CancelToken.new
def keepTask := keep keptTask (BaseIO.asTask (prio := .dedicated) untilCanceled)
def keepMutex := keep keptMutex Std.BaseMutex.new
def keepRecMutex := keep keptRecMutex Std.BaseRecursiveMutex.new
def keepSharedMutex := keep keptSharedMutex Std.BaseSharedMutex.new
def keepCondvar := keep keptCondvar waiting
def keepSolver := keep keptSolver Cadical.Internal.Solver.new

/-- Whether the task ends within 0.15 s. -/
def ends (t : Task α) : BaseIO Bool := do
  for _ in [0:15] do
    if ← IO.hasFinished t then return true
    IO.sleep 10
  return false

def of (ext : EnvExtension (Option α)) : CommandElabM α := do
  let some it := ext.getState (← getEnv) | throwError "nobody kept one"
  return it

/-- Which state each is in, and how long the text is, so that every edit asks again. -/
def ask : CommandElabM Unit := do
  let mutex ← of keptMutex
  let free ← mutex.tryLock
  if free then mutex.unlock
  let recMutex ← of keptRecMutex
  -- (this thread may take it again, so another one tries)
  let freeRec := (← BaseIO.asTask (prio := .dedicated) do
    let free ← recMutex.tryLock
    if free then recMutex.unlock
    return free).get
  let sharedMutex ← of keptSharedMutex
  let freeShared ← sharedMutex.tryWrite
  if freeShared then sharedMutex.unlockWrite
  let solver ← of keptSolver
  logInfo m!"{(← getFileMap).source.length}: \
    promise {← (← of keptPromise).isResolved}, token {← (← of keptToken).isSet}, task {← ends (← of keptTask)}, \
    mutex {free}, recursive {freeRec}, shared {freeShared}, condvar {← ends (← of keptCondvar).2}, \
    solver {(← solver.vars)}"

/-- Changes each of them. -/
def change : CommandElabM Unit := do
  (← of keptPromise).resolve 5
  (← of keptToken).set
  IO.cancel (← of keptTask)
  discard (← of keptMutex).tryLock
  discard (← of keptRecMutex).tryLock
  discard (← of keptSharedMutex).tryRead
  (← of keptCondvar).1.notifyAll
  (← of keptSolver).add 7
-- lsp-edits: first version
import Keeping
-- spec 043 FR19: a command leaves something with a state in the environment, and one below it changes that. After an edit
-- above the first, stock Lean elaborates it again: the new one is in its first state when it's asked. `ask` reads the
-- text, so that each edit asks again; and each edits a proof right above another of the commands.
-- lsp-edits: after the same edits
open Lean Elab Command
theorem abovePromise : 0 = 0 := by exact rfl
run_cmd keepPromise
theorem aboveToken : 1 = 1 := by exact rfl
run_cmd keepToken
theorem aboveTask : 2 = 2 := by exact rfl
run_cmd keepTask
theorem aboveMutex : 3 = 3 := by exact rfl
run_cmd keepMutex
theorem aboveRecMutex : 4 = 4 := by exact rfl
run_cmd keepRecMutex
theorem aboveSharedMutex : 5 = 5 := by exact rfl
run_cmd keepSharedMutex
theorem aboveCondvar : 6 = 6 := by exact rfl
run_cmd keepCondvar
theorem aboveSolver : 7 = 7 := by exact rfl
run_cmd keepSolver
run_cmd ask
run_cmd change
run_cmd ask
theorem last (n : Nat) : n + 0 = n := rfl
-- lsp-edits: next version
import Keeping
-- spec 043 FR19: a command leaves something with a state in the environment, and one below it changes that. After an edit
-- above the first, stock Lean elaborates it again: the new one is in its first state when it's asked. `ask` reads the
-- text, so that each edit asks again; and each edits a proof right above another of the commands.
-- lsp-edits: after the same edits
open Lean Elab Command
theorem abovePromise : 0 = 0 := by exact (rfl)
run_cmd keepPromise
theorem aboveToken : 1 = 1 := by exact rfl
run_cmd keepToken
theorem aboveTask : 2 = 2 := by exact rfl
run_cmd keepTask
theorem aboveMutex : 3 = 3 := by exact rfl
run_cmd keepMutex
theorem aboveRecMutex : 4 = 4 := by exact rfl
run_cmd keepRecMutex
theorem aboveSharedMutex : 5 = 5 := by exact rfl
run_cmd keepSharedMutex
theorem aboveCondvar : 6 = 6 := by exact rfl
run_cmd keepCondvar
theorem aboveSolver : 7 = 7 := by exact rfl
run_cmd keepSolver
run_cmd ask
run_cmd change
run_cmd ask
theorem last (n : Nat) : n + 0 = n := rfl
-- lsp-edits: next version
import Keeping
-- spec 043 FR19: a command leaves something with a state in the environment, and one below it changes that. After an edit
-- above the first, stock Lean elaborates it again: the new one is in its first state when it's asked. `ask` reads the
-- text, so that each edit asks again; and each edits a proof right above another of the commands.
-- lsp-edits: after the same edits
open Lean Elab Command
theorem abovePromise : 0 = 0 := by exact (rfl)
run_cmd keepPromise
theorem aboveToken : 1 = 1 := by exact (rfl)
run_cmd keepToken
theorem aboveTask : 2 = 2 := by exact rfl
run_cmd keepTask
theorem aboveMutex : 3 = 3 := by exact rfl
run_cmd keepMutex
theorem aboveRecMutex : 4 = 4 := by exact rfl
run_cmd keepRecMutex
theorem aboveSharedMutex : 5 = 5 := by exact rfl
run_cmd keepSharedMutex
theorem aboveCondvar : 6 = 6 := by exact rfl
run_cmd keepCondvar
theorem aboveSolver : 7 = 7 := by exact rfl
run_cmd keepSolver
run_cmd ask
run_cmd change
run_cmd ask
theorem last (n : Nat) : n + 0 = n := rfl
-- lsp-edits: next version
import Keeping
-- spec 043 FR19: a command leaves something with a state in the environment, and one below it changes that. After an edit
-- above the first, stock Lean elaborates it again: the new one is in its first state when it's asked. `ask` reads the
-- text, so that each edit asks again; and each edits a proof right above another of the commands.
-- lsp-edits: after the same edits
open Lean Elab Command
theorem abovePromise : 0 = 0 := by exact (rfl)
run_cmd keepPromise
theorem aboveToken : 1 = 1 := by exact (rfl)
run_cmd keepToken
theorem aboveTask : 2 = 2 := by exact (rfl)
run_cmd keepTask
theorem aboveMutex : 3 = 3 := by exact rfl
run_cmd keepMutex
theorem aboveRecMutex : 4 = 4 := by exact rfl
run_cmd keepRecMutex
theorem aboveSharedMutex : 5 = 5 := by exact rfl
run_cmd keepSharedMutex
theorem aboveCondvar : 6 = 6 := by exact rfl
run_cmd keepCondvar
theorem aboveSolver : 7 = 7 := by exact rfl
run_cmd keepSolver
run_cmd ask
run_cmd change
run_cmd ask
theorem last (n : Nat) : n + 0 = n := rfl
-- lsp-edits: next version
import Keeping
-- spec 043 FR19: a command leaves something with a state in the environment, and one below it changes that. After an edit
-- above the first, stock Lean elaborates it again: the new one is in its first state when it's asked. `ask` reads the
-- text, so that each edit asks again; and each edits a proof right above another of the commands.
-- lsp-edits: after the same edits
open Lean Elab Command
theorem abovePromise : 0 = 0 := by exact (rfl)
run_cmd keepPromise
theorem aboveToken : 1 = 1 := by exact (rfl)
run_cmd keepToken
theorem aboveTask : 2 = 2 := by exact (rfl)
run_cmd keepTask
theorem aboveMutex : 3 = 3 := by exact (rfl)
run_cmd keepMutex
theorem aboveRecMutex : 4 = 4 := by exact rfl
run_cmd keepRecMutex
theorem aboveSharedMutex : 5 = 5 := by exact rfl
run_cmd keepSharedMutex
theorem aboveCondvar : 6 = 6 := by exact rfl
run_cmd keepCondvar
theorem aboveSolver : 7 = 7 := by exact rfl
run_cmd keepSolver
run_cmd ask
run_cmd change
run_cmd ask
theorem last (n : Nat) : n + 0 = n := rfl
-- lsp-edits: next version
import Keeping
-- spec 043 FR19: a command leaves something with a state in the environment, and one below it changes that. After an edit
-- above the first, stock Lean elaborates it again: the new one is in its first state when it's asked. `ask` reads the
-- text, so that each edit asks again; and each edits a proof right above another of the commands.
-- lsp-edits: after the same edits
open Lean Elab Command
theorem abovePromise : 0 = 0 := by exact (rfl)
run_cmd keepPromise
theorem aboveToken : 1 = 1 := by exact (rfl)
run_cmd keepToken
theorem aboveTask : 2 = 2 := by exact (rfl)
run_cmd keepTask
theorem aboveMutex : 3 = 3 := by exact (rfl)
run_cmd keepMutex
theorem aboveRecMutex : 4 = 4 := by exact (rfl)
run_cmd keepRecMutex
theorem aboveSharedMutex : 5 = 5 := by exact rfl
run_cmd keepSharedMutex
theorem aboveCondvar : 6 = 6 := by exact rfl
run_cmd keepCondvar
theorem aboveSolver : 7 = 7 := by exact rfl
run_cmd keepSolver
run_cmd ask
run_cmd change
run_cmd ask
theorem last (n : Nat) : n + 0 = n := rfl
-- lsp-edits: next version
import Keeping
-- spec 043 FR19: a command leaves something with a state in the environment, and one below it changes that. After an edit
-- above the first, stock Lean elaborates it again: the new one is in its first state when it's asked. `ask` reads the
-- text, so that each edit asks again; and each edits a proof right above another of the commands.
-- lsp-edits: after the same edits
open Lean Elab Command
theorem abovePromise : 0 = 0 := by exact (rfl)
run_cmd keepPromise
theorem aboveToken : 1 = 1 := by exact (rfl)
run_cmd keepToken
theorem aboveTask : 2 = 2 := by exact (rfl)
run_cmd keepTask
theorem aboveMutex : 3 = 3 := by exact (rfl)
run_cmd keepMutex
theorem aboveRecMutex : 4 = 4 := by exact (rfl)
run_cmd keepRecMutex
theorem aboveSharedMutex : 5 = 5 := by exact (rfl)
run_cmd keepSharedMutex
theorem aboveCondvar : 6 = 6 := by exact rfl
run_cmd keepCondvar
theorem aboveSolver : 7 = 7 := by exact rfl
run_cmd keepSolver
run_cmd ask
run_cmd change
run_cmd ask
theorem last (n : Nat) : n + 0 = n := rfl
-- lsp-edits: next version
import Keeping
-- spec 043 FR19: a command leaves something with a state in the environment, and one below it changes that. After an edit
-- above the first, stock Lean elaborates it again: the new one is in its first state when it's asked. `ask` reads the
-- text, so that each edit asks again; and each edits a proof right above another of the commands.
-- lsp-edits: after the same edits
open Lean Elab Command
theorem abovePromise : 0 = 0 := by exact (rfl)
run_cmd keepPromise
theorem aboveToken : 1 = 1 := by exact (rfl)
run_cmd keepToken
theorem aboveTask : 2 = 2 := by exact (rfl)
run_cmd keepTask
theorem aboveMutex : 3 = 3 := by exact (rfl)
run_cmd keepMutex
theorem aboveRecMutex : 4 = 4 := by exact (rfl)
run_cmd keepRecMutex
theorem aboveSharedMutex : 5 = 5 := by exact (rfl)
run_cmd keepSharedMutex
theorem aboveCondvar : 6 = 6 := by exact (rfl)
run_cmd keepCondvar
theorem aboveSolver : 7 = 7 := by exact rfl
run_cmd keepSolver
run_cmd ask
run_cmd change
run_cmd ask
theorem last (n : Nat) : n + 0 = n := rfl
-- lsp-edits: next version
import Keeping
-- spec 043 FR19: a command leaves something with a state in the environment, and one below it changes that. After an edit
-- above the first, stock Lean elaborates it again: the new one is in its first state when it's asked. `ask` reads the
-- text, so that each edit asks again; and each edits a proof right above another of the commands.
-- lsp-edits: after the same edits
open Lean Elab Command
theorem abovePromise : 0 = 0 := by exact (rfl)
run_cmd keepPromise
theorem aboveToken : 1 = 1 := by exact (rfl)
run_cmd keepToken
theorem aboveTask : 2 = 2 := by exact (rfl)
run_cmd keepTask
theorem aboveMutex : 3 = 3 := by exact (rfl)
run_cmd keepMutex
theorem aboveRecMutex : 4 = 4 := by exact (rfl)
run_cmd keepRecMutex
theorem aboveSharedMutex : 5 = 5 := by exact (rfl)
run_cmd keepSharedMutex
theorem aboveCondvar : 6 = 6 := by exact (rfl)
run_cmd keepCondvar
theorem aboveSolver : 7 = 7 := by exact (rfl)
run_cmd keepSolver
run_cmd ask
run_cmd change
run_cmd ask
theorem last (n : Nat) : n + 0 = n := rfl
