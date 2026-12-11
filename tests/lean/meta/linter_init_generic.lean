import Lean
open Lean Linter

/-! Linter.Init's monad-generic logLint, logLintIf, getLinterOptions and Options.toLinterOptions
(fetched through `evalConst`, so the compiled generic entries run rather than specializations)
against Lean at CoreM: the lint warning with its note and tags, logLintIf with the option off, on,
and turned on by `linter.all`, and the linter options the readers build. -/

abbrev LogIfRaw := Unit → NonScalar → NonScalar → NonScalar → NonScalar → NonScalar → Lean.Option Bool → Syntax → MessageData → NonScalar
abbrev LogRaw := Unit → NonScalar → NonScalar → NonScalar → NonScalar → Lean.Option Bool → Syntax → MessageData → NonScalar
abbrev GetRaw := Unit → NonScalar → NonScalar → NonScalar → NonScalar

unsafe def logLintIfC (opt : Lean.Option Bool) (stx : Syntax) (msg : MessageData) : CoreM Unit := do
  let f ← IO.ofExcept <| (← getEnv).evalConst LogIfRaw (← getOptions) ``logLintIf
  unsafeCast (f () (unsafeCast (inferInstance : Monad CoreM)) (unsafeCast (inferInstance : MonadLog CoreM))
    (unsafeCast (inferInstance : AddMessageContext CoreM)) (unsafeCast (inferInstance : MonadOptions CoreM))
    (unsafeCast (inferInstance : MonadEnv CoreM)) opt stx msg)

unsafe def logLintC (opt : Lean.Option Bool) (stx : Syntax) (msg : MessageData) : CoreM Unit := do
  let f ← IO.ofExcept <| (← getEnv).evalConst LogRaw (← getOptions) ``logLint
  unsafeCast (f () (unsafeCast (inferInstance : Monad CoreM)) (unsafeCast (inferInstance : MonadLog CoreM))
    (unsafeCast (inferInstance : AddMessageContext CoreM)) (unsafeCast (inferInstance : MonadOptions CoreM))
    opt stx msg)

unsafe def getLinterOptionsC : CoreM LinterOptions := do
  let f ← IO.ofExcept <| (← getEnv).evalConst GetRaw (← getOptions) ``getLinterOptions
  unsafeCast (f () (unsafeCast (inferInstance : Monad CoreM)) (unsafeCast (inferInstance : MonadOptions CoreM))
    (unsafeCast (inferInstance : MonadEnv CoreM)))

unsafe def test : CoreM Unit := do
  let stx := Syntax.ident .none "x".toRawSubstring `x []
  logLintC linter.missingDocs stx m!"plain lint"
  logLintIfC linter.missingDocs stx m!"not shown: missingDocs is off by default"
  logLintIfC linter.unusedVariables stx m!"shown: unusedVariables is on by default"
  withOptions (·.setBool `linter.missingDocs true) do
    logLintIfC linter.missingDocs stx m!"shown: missingDocs set"
  withOptions (·.setBool `linter.all true) do
    logLintIfC linter.missingDocs stx m!"shown: linter.all"
  withOptions (·.setBool `linter.all true |>.setBool `linter.missingDocs false) do
    logLintIfC linter.missingDocs stx m!"not shown: missingDocs off beats linter.all"
  let lo ← withOptions (·.setBool `linter.all true) getLinterOptionsC
  IO.println s!"{lo.toOptions.getBool `linter.all} {getLinterValue linter.missingDocs lo} {lo.linterSets.size}"
  let msgs := (← Core.getMessageLog).toList
  for m in msgs do
    IO.println s!"{m.data.hasTag (· == linterMessageTag)} {m.data.hasTag (· == `linter.missingDocs)} {m.severity == .warning}"

#eval test
