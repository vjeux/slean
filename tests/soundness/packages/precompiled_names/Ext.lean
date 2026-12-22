import Lean
/-! A library that is precompiled for the modules of a library with `precompileImports` alone, whose
extension keeps what one of its functions answers. -/
@[noinline] def Ext.word (n : Nat) : String := if n = 0 then "zero" else "some"
initialize Ext.answer : Lean.SimplePersistentEnvExtension Unit String ←
  Lean.registerSimplePersistentEnvExtension {
    addEntryFn := fun s _ => s
    addImportedFn := fun entries => Ext.word (entries.foldl (· + ·.size) 0)
  }
