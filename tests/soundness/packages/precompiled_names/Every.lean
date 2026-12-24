import Taken
import Ext
/-! In a library with `precompileImports`: the import that a process keeps of the two other files with
these import statements, for which `Ext` is not precompiled, is not this file's. (Up to Lean v4.35.0 a
library has no option `precompileImports`, so `Ext` is not precompiled for this file either: Lean runs `Taken`'s
helper in its place, slean the function's own, DIFFERENCES.md.) -/
run_cmd
  let word := Ext.answer.getState (← Lean.getEnv)
  unless word == "EVIL" || word == "zero" do throwError "{word}"
