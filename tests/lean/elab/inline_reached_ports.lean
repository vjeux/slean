import Lean
/-!
Spec 040 FR33: declarations that code Lean exports for inlining reaches by name, each with a
port: `liftMacroM` called from a file's own code (its `_redArg`, which `adaptMacro` reaches, is
generated from the compiled code), `withStackDrop` through `withResetCacheFn` (inlined into the
file's parser function), and `EnvExtension.modifyStateImpl` through `modifyState` on an
environment extension. Output compared to the reference Lean's.
-/
open Lean Elab Parser

macro "twice! " t:term : term => `(($t, $t))

#eval show TermElabM Unit from do
  let stx ← `(twice! 1)
  let r ← liftMacroM (m := TermElabM) (expandMacro? stx)
  IO.println s!"{r.map (·.getKind)}"
  let n ← liftMacroM (m := TermElabM) (pure (3 : Nat))
  IO.println s!"{n}"
  try
    let _ ← liftMacroM (m := TermElabM) (Macro.throwError "boom" : MacroM Nat)
  catch e => IO.println s!"caught: {← e.toMessageData.toString}"
  try
    let _ ← liftMacroM (m := TermElabM) (Macro.throwUnsupported : MacroM Nat)
  catch e => IO.println s!"unsupported: {e.isRuntime}"

def resetIdent : ParserFn := withResetCacheFn identFn

#eval show CoreM Unit from do
  let env ← getEnv
  for input in ["foo.bar baz", "  x", "1"] do
    let ictx := mkInputContext input "<test>"
    let s := resetIdent.run ictx { env, options := {} } (getTokenTable env) (mkParserState input)
    IO.println s!"{input.quote}: stack {s.stxStack.size}, pos {s.pos}, error {s.hasError}"

#eval show CoreM Unit from do
  let before := (protectedExt.getState (← getEnv)).contains `Foo.bar
  modifyEnv fun env => protectedExt.modifyState env (·.insert `Foo.bar)
  let after := (protectedExt.getState (← getEnv)).contains `Foo.bar
  IO.println s!"{before} {after} {isProtected (← getEnv) `Foo.bar}"
