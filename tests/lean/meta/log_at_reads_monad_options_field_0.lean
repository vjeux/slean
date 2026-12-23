import Lean
/-!
spec 023 FR27: `Lean.logAt` on the dictionaries of the caller's monad. A call of it in this file is
specialized, so it is reached through two generic functions of Lean's that end in it, taken by their
names (`evalConst`; in slean both are Rust ports): `logLint` logs a warning, `logException` an error.
A warning logged while `getOptions` (the first of `MonadOptions`' two fields) says `warningAsError` is
logged as an error; the unrestricted read (the second field) must not be the one consulted.
-/
open Lean

universe u
/-- The compiled code of the constant `c`, whose value is `f`. -/
unsafe def codeUnsafe {β : Type u} (f : β) (env : Environment) (c : Name) : β :=
  match env.evalConst NonScalar {} c (checkMeta := false) with
  | .ok g => unsafeCast g
  | .error e => @panic β ⟨f⟩ e
@[implemented_by codeUnsafe]
def code {β : Type u} (f : β) (_env : Environment) (_c : Name) : β := f

set_option warn.classDefReducibility false

abbrev M := StateT (Array Message) IO

def logInst : MonadLog M where
  getFileMap := pure (FileMap.ofString "first\nsecond\nthird\n")
  getRef := pure (Syntax.mkNumLit "0" (.synthetic ⟨6⟩ ⟨12⟩))
  getFileName := pure "log_at.lean"
  hasErrors := return (← get).any (·.severity == .error)
  logMessage := fun m => modify (·.push m)

def ctxInst : AddMessageContext M where
  addMessageContext m := return m!"in context: {m}"

def optsInst (asError unrestricted : Bool) : MonadOptions M where
  getOptions := pure (({} : Options).setBool `warningAsError asError)
  getOptionsUnrestricted := pure (({} : Options).setBool `warningAsError unrestricted)

run_meta
  let env ← getEnv
  let logLint := @code _ @Linter.logLint env ``Linter.logLint
  let logException := @code _ @Elab.logException env ``Elab.logException
  let internal ← registerInternalExceptionId `logAtTest
  let here := Syntax.mkNumLit "1" (.synthetic ⟨0⟩ ⟨5⟩)
  for (asError, unrestricted) in [(true, false), (false, true), (true, true), (false, false)] do
    let opts := optsInst asError unrestricted
    let lint (ref : Syntax) (m : MessageData) : M Unit :=
      @logLint M inferInstance logInst ctxInst opts Linter.linter.unusedVariables ref m
    let exception (e : Exception) : M Unit :=
      @logException M inferInstance logInst ctxInst opts inferInstance e
    let run : M Unit := do
      lint here m!"a warning"
      lint .missing m!"a warning without a position"
      exception (.error here m!"an error")
      exception (.error .missing m!"an error without a position")
      exception (.error here m!"{mkApp2 (mkConst ``sorryAx [1]) (mkConst ``Nat) (mkConst ``true)}")
      exception (.internal internal)
    let ((), msgs) ← run.run #[]
    IO.println s!"warningAsError {asError}, unrestricted {unrestricted}:"
    for m in msgs do
      IO.print (← m.toString)
