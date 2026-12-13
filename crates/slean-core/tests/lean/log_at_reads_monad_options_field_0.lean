import Lean
/-!
Test of the instance-generic `Lean.logAt` (spec 021 FR17) on the shared layer's Rust form (the
expectation is the compiled original's, which the file also ran against while the hybrid build
linked it). `logWith` takes the instance dictionaries as parameters and is never specialized, so
the call to `logAt` stays the generic one. A warning logged while `getOptions` (the first of
`MonadOptions`' two fields) says `warningAsError` must be logged as an error; the unrestricted read
(the second field, here without the option) must not be the one consulted.
-/
open Lean

set_option warn.classDefReducibility false

abbrev M := StateT (Array Message) IO

def logInst : MonadLog M where
  getFileMap := pure default
  getRef := pure .missing
  getFileName := pure "log_at_reads_monad_options_field_0.lean"
  hasErrors := return (← get).any (·.severity == .error)
  logMessage := fun m => modify (·.push m)

def ctxInst : AddMessageContext M where
  addMessageContext := pure

def optsInst : MonadOptions M where
  getOptions := pure (({} : Options).setBool `warningAsError true)
  getOptionsUnrestricted := pure {}

/-- `logAt` over dictionaries it receives (never specialized: the call stays the generic one). -/
@[noinline, nospecialize] def logWith (m : Monad M) (log : MonadLog M)
    (ctx : AddMessageContext M) (opts : MonadOptions M) : M Unit :=
  @logAt M m log ctx opts .missing m!"w" .warning false

def main : IO UInt32 := do
  let ((), msgs) ← (logWith inferInstance logInst ctxInst optsInst).run #[]
  match msgs.toList with
  | [msg] =>
    if msg.severity == .error then
      IO.println "logAt: the warning was logged as an error (getOptions read)"
      return 0
    IO.println "logAt: the warning stayed a warning: warningAsError was not read from getOptions"
    return 1
  | _ =>
    IO.println s!"logAt: {msgs.size} messages logged, expected 1"
    return 1
