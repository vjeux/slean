import Lean
/-!
Spec 001 FR1: `Lean.Elab.liftMacroM` and `adaptMacro` run from a file's own code, through the
monad-generic entry (slean-elab's `lift_macro_m_entry`): a macro expansion, a value, a macro error
(`throwErrorAt`), unsupported syntax (`throwUnsupportedSyntax`), a macro's traces (added oldest
first, under an enabled trace class), the next macro scope a macro's fresh names leave behind,
`adaptMacro`, and the maximum-recursion-depth error (`throwMaxRecDepthAt`, a runtime exception
`try` lets through). Output compared to the reference Lean's.
-/
open Lean Elab

macro "twice! " t:term : term => `(($t, $t))

#eval show TermElabM Unit from do
  let stx ← `(twice! 1)
  let r ← liftMacroM (m := TermElabM) (expandMacro? stx)
  IO.println s!"expanded: {r.map (·.getKind)}"
  let n ← liftMacroM (m := TermElabM) (pure (3 : Nat))
  IO.println s!"value: {n}"
  try
    let _ ← liftMacroM (m := TermElabM) (Macro.throwError "boom" : MacroM Nat)
  catch e => IO.println s!"error: {← e.toMessageData.toString}"
  try
    let _ ← liftMacroM (m := TermElabM) (Macro.throwUnsupported : MacroM Nat)
  catch e => IO.println s!"unsupported: {e.isRuntime}"

set_option trace.Meta.debug true in
#eval show TermElabM Unit from do
  let n ← liftMacroM (m := TermElabM) do
    Macro.trace `Meta.debug "first"
    Macro.trace `Meta.debug "second"
    pure (7 : Nat)
  IO.println s!"traced value: {n}"

#eval show Command.CommandElabM Unit from do
  let s1 ← liftMacroM (m := Command.CommandElabM) (withFreshMacroScope do let x ← `(x); pure x.raw)
  let s2 ← liftMacroM (m := Command.CommandElabM) (withFreshMacroScope do let x ← `(x); pure x.raw)
  IO.println s!"fresh names differ: {s1 != s2}"
  let stx ← `(twice! 2)
  let e ← adaptMacro (m := Command.CommandElabM) (fun s => do
    match ← Macro.expandMacro? s with
    | some s' => pure s'
    | none => Macro.throwUnsupported) stx
  IO.println s!"adaptMacro: {e.getKind}"

#eval show TermElabM Unit from do
  let _ ← liftMacroM (m := TermElabM) (Macro.throwError maxRecDepthErrorMessage : MacroM Nat)
  IO.println "not reached"
