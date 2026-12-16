import Lean
open Lean

/-! `optionDeclsRef`'s initFn (Options.lean:115), the first init step of the all-Rust start-up,
against Lean: options registered at start-up are found, `register_option` adds one (through
the reference), and getOptionDecl reports an unknown option. -/

register_option myTestOpt : Nat := {
  defValue := 3
  descr := "a test option"
}

#eval show IO Unit from do
  let decls ← getOptionDecls
  IO.println [decls.contains `pp.all, decls.contains `maxHeartbeats, decls.contains `myTestOpt]
  IO.println (repr (← getOptionDecl `pp.all).defValue)

#eval show IO Unit from do
  try
    let _ ← getOptionDecl `no.such.option
    IO.println "found"
  catch e => IO.println s!"error: {e}"
