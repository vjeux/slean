import Lake
open System Lake DSL

/-! A `grind` goal as a package's code sees it: C that reads and writes the goal's reference by itself
(`reader.c`, run when `Reads` is built); a solver extension, registered by an `initialize` of an imported
module, whose callbacks read every field (`Solver`); and a program that works with goals itself (`Main`).
Each puts what it saw into the name of an axiom. -/

package grind_states

target reader.o pkg : FilePath := do
  let o := pkg.buildDir / "c" / "reader.o"
  let src ← inputTextFile <| pkg.dir / "reader.c"
  buildO o src #["-I", (← getLeanIncludeDir).toString] #["-fPIC"] "cc"

extern_lib libreader pkg := do
  let o ← reader.o.fetch
  buildStaticLib (pkg.staticLibDir / nameToStaticLib "reader") #[o]

@[default_target]
lean_lib Reader where
  precompileModules := true

@[default_target]
lean_lib Reads

@[default_target]
lean_lib Solver

@[default_target]
lean_exe goals where
  root := `Main
  supportInterpreter := true

lean_lib Checks where
  roots := #[`CheckReader, `CheckSolver]

lean_lib ProgramChecks where
  roots := #[`CheckProgram]
  needs := #[`@/goals]
