import Lean
open Lean

/-! Start-up code ported for the all-Rust binary, against Lean: InternalExceptionId's
`internalExceptionsRef` (ids registered at start-up resolve to their names), and the trace
classes of Formatter, Parenthesizer and Meta.Match (their `trace.*` options, with the declaration
that registered them, and which ones are inherited). -/

#eval show CoreM Unit from do
  IO.println (← Elab.postponeExceptionId.getName)
  IO.println (← Elab.unsupportedSyntaxExceptionId.getName)
  IO.println (← Elab.abortTermExceptionId.getName)

#eval show CoreM Unit from do
  let inh ← inheritedTraceOptions.get
  for n in [`PrettyPrinter.format, `PrettyPrinter.format.backtrack, `PrettyPrinter.format.input,
      `PrettyPrinter.parenthesize, `PrettyPrinter.parenthesize.backtrack,
      `PrettyPrinter.parenthesize.input, `Meta.Match] do
    let opt := `trace ++ n
    let d ← getOptionDecl opt
    IO.println s!"{opt} {d.defValue} {inh.contains opt} {d.declName.isInternal}"
