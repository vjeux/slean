-- lsp-edits: module Following
import Lean
import Std.Sync
open Lean Elab Command

/-- What a command leaves for others below it: a promise and a task that ends once it's resolved, a channel and what the
first one gets who receives from it, a task and one that waits for it. -/
initialize promise : IO.Ref (Option (IO.Promise Nat)) ← IO.mkRef none
initialize follower : IO.Ref (Option (Task Unit)) ← IO.mkRef none
initialize channel : IO.Ref (Option (Std.CloseableChannel Nat)) ← IO.mkRef none
initialize receiver : IO.Ref (Option (Task (Option Nat))) ← IO.mkRef none
initialize runs : IO.Ref (Option (Task Unit)) ← IO.mkRef none
initialize waits : IO.Ref (Option (Task Unit)) ← IO.mkRef none

def of (r : IO.Ref (Option α)) : IO α := do
  let some it ← r.get | throw (.userError "nobody kept one")
  return it

def keep : CommandElabM Unit := do
  let p : IO.Promise Nat ← IO.Promise.new
  promise.set (some p)
  follower.set (some (p.result?.map (sync := true) fun _ => ()))
  let ch : Std.CloseableChannel Nat ← Std.CloseableChannel.new
  channel.set (some ch)
  receiver.set (some (← ch.recv))
  let t ← BaseIO.asTask (prio := .dedicated) do while !(← IO.checkCanceled) do IO.sleep 1
  runs.set (some t)
  waits.set (some (t.map (sync := true) id))

/-- Changes nothing, resolves the promise, sends to the channel or cancels the task. -/
elab "act " n:num : tactic => do
  match n.getNat with
  | 1 => (← of promise).resolve 5
  | 2 => discard <| (← of channel).send 5
  | 3 => IO.cancel (← of runs); discard <| IO.wait (← of runs)
  | _ => pure ()
def ended (r : IO.Ref (Option (Task α))) : IO Bool := do IO.hasFinished (← of r)
-- lsp-edits: first version
import Following
-- spec 043 FR19: a task ends when what it waits for has: a promise that another command resolves, a channel that it sends
-- to, a task that it cancels. Whoever asked for the state of one that hadn't ended is asked again after an edit.
-- lsp-edits: after the same edits
run_cmd keep
theorem resolves : 1 = 1 := by act 0; exact rfl
theorem sends : 1 = 1 := by act 0; exact rfl
theorem cancels : 1 = 1 := by act 0; exact rfl
#eval ended follower
#eval ended receiver
#eval ended waits
theorem last (n : Nat) : n + 0 = n := rfl
-- lsp-edits: next version
import Following
-- spec 043 FR19: a task ends when what it waits for has: a promise that another command resolves, a channel that it sends
-- to, a task that it cancels. Whoever asked for the state of one that hadn't ended is asked again after an edit.
-- lsp-edits: after the same edits
run_cmd keep
theorem resolves : 1 = 1 := by act 1; exact rfl
theorem sends : 1 = 1 := by act 0; exact rfl
theorem cancels : 1 = 1 := by act 0; exact rfl
#eval ended follower
#eval ended receiver
#eval ended waits
theorem last (n : Nat) : n + 0 = n := rfl
-- lsp-edits: next version
import Following
-- spec 043 FR19: a task ends when what it waits for has: a promise that another command resolves, a channel that it sends
-- to, a task that it cancels. Whoever asked for the state of one that hadn't ended is asked again after an edit.
-- lsp-edits: after the same edits
run_cmd keep
theorem resolves : 1 = 1 := by act 1; exact rfl
theorem sends : 1 = 1 := by act 2; exact rfl
theorem cancels : 1 = 1 := by act 0; exact rfl
#eval ended follower
#eval ended receiver
#eval ended waits
theorem last (n : Nat) : n + 0 = n := rfl
-- lsp-edits: next version
import Following
-- spec 043 FR19: a task ends when what it waits for has: a promise that another command resolves, a channel that it sends
-- to, a task that it cancels. Whoever asked for the state of one that hadn't ended is asked again after an edit.
-- lsp-edits: after the same edits
run_cmd keep
theorem resolves : 1 = 1 := by act 1; exact rfl
theorem sends : 1 = 1 := by act 2; exact rfl
theorem cancels : 1 = 1 := by act 3; exact rfl
#eval ended follower
#eval ended receiver
#eval ended waits
theorem last (n : Nat) : n + 0 = n := rfl
