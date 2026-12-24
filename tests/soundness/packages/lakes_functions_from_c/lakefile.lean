import Lake
open System Lake DSL

/-! A package whose precompiled libraries call functions of Lake's: one that has C code, and one that has none. In stock Lean's
process such a call runs what the function's definition says. (The build loads Lake's own library beside the first.) -/

package lakes_functions

target c.o pkg : FilePath := do
  let src ← inputTextFile <| pkg.dir / "c.c"
  buildO (pkg.buildDir / "c.o") src #["-I", (← getLeanIncludeDir).toString] #["-fPIC"] "cc"

@[default_target]
lean_lib WithC where
  precompileModules := true
  moreLinkObjs := #[c.o]

@[default_target]
lean_lib ReadsLakes where
  precompileModules := true
  moreLinkObjs := #[c.o]

/-! Without C code: slean's `lean` keeps it in memory, beside the other ones. -/
@[default_target]
lean_lib Beside where
  precompileModules := true

lean_lib Checks where
  roots := #[`CheckBeside, `CheckByName, `CheckCalledBack, `CheckRight, `CheckSet, `CheckSetByLake]
