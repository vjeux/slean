import Taken
import Ext
/-! In a library with `precompileImports`: the import that a process keeps of the two other files with
these import statements, for which `Ext` is not precompiled, is not this file's. -/
run_cmd
  let word := Ext.answer.getState (← Lean.getEnv)
  unless word == "zero" do throwError "{word}"
