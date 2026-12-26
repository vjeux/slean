-- lsp-edits: module Copying
import Lean
open Lean Elab Command

/-- What a command leaves for others below it: a promise with its task, and a thunk. -/
initialize promise : IO.Ref (Option (IO.Promise Nat)) ← IO.mkRef none
initialize later : IO.Ref (Option (Thunk Nat)) ← IO.mkRef none

def of (r : IO.Ref (Option α)) : IO α := do
  let some it ← r.get | throw (.userError "nobody kept one")
  return it

def keep : CommandElabM Unit := do
  promise.set (some (← IO.Promise.new))
  later.set (some (Thunk.mk fun _ => 7))

/-- Changes nothing, resolves the promise, or asks for the thunk's value. -/
elab "act " n:num : tactic => do
  match n.getNat with
  | 1 => (← of promise).resolve 5
  | 2 => if (← of later).get = 0 then throwError "no"
  | _ => pure ()

def said (x : IO α) : IO String := do
  try discard x; return "copied" catch e => return toString e
-- lsp-edits: first version
import Copying
-- spec 043 FR19: `Runtime.deepCopy` (Lean 4.37) fails for what has no value yet, and copies it once it has one: whoever was told that
-- it can't is asked again after an edit.
-- lsp-edits: after the same edits
run_cmd keep
theorem resolves : 1 = 1 := by act 0; exact rfl
theorem asks : 1 = 1 := by act 0; exact rfl
#eval do said (Runtime.deepCopy (← of promise))
#eval do said (Runtime.deepCopy (← of promise).result?)
#eval do said (Runtime.deepCopy (← of later))
#eval do said (Runtime.deepCopy #[1, 2])
theorem last (n : Nat) : n + 0 = n := rfl
-- lsp-edits: next version
import Copying
-- spec 043 FR19: `Runtime.deepCopy` (Lean 4.37) fails for what has no value yet, and copies it once it has one: whoever was told that
-- it can't is asked again after an edit.
-- lsp-edits: after the same edits
run_cmd keep
theorem resolves : 1 = 1 := by act 1; exact rfl
theorem asks : 1 = 1 := by act 0; exact rfl
#eval do said (Runtime.deepCopy (← of promise))
#eval do said (Runtime.deepCopy (← of promise).result?)
#eval do said (Runtime.deepCopy (← of later))
#eval do said (Runtime.deepCopy #[1, 2])
theorem last (n : Nat) : n + 0 = n := rfl
-- lsp-edits: next version
import Copying
-- spec 043 FR19: `Runtime.deepCopy` (Lean 4.37) fails for what has no value yet, and copies it once it has one: whoever was told that
-- it can't is asked again after an edit.
-- lsp-edits: after the same edits
run_cmd keep
theorem resolves : 1 = 1 := by act 1; exact rfl
theorem asks : 1 = 1 := by act 2; exact rfl
#eval do said (Runtime.deepCopy (← of promise))
#eval do said (Runtime.deepCopy (← of promise).result?)
#eval do said (Runtime.deepCopy (← of later))
#eval do said (Runtime.deepCopy #[1, 2])
theorem last (n : Nat) : n + 0 = n := rfl
