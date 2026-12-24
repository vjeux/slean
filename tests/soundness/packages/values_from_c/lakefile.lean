import Lake
open System Lake DSL

/-! Values that only C code makes (`values.c`): a `Bool` that is 4, a number past the last constructor, of an enumeration
and of a type whose constructors have fields, and an object without fields where `lean.h` has a scalar. Lean's compiled C
code takes them: any `Bool` but 0 for `true`, the numbers for the last constructor, the object by its tag. A program and a
library that slean compiles do the same (spec 015 FR40), also one that it holds in memory (`memory`), and so do the
functions of Lean's own library wherever they run; a file's own functions, interpreted and compiled just in time, end with
"incomplete case" for all but the object. -/

package values_from_c

require memory from "memory"

target values.o pkg : FilePath := do
  let o := pkg.buildDir / "c" / "values.o"
  let src ← inputTextFile <| pkg.dir / "values.c"
  buildO o src #["-I", (← getLeanIncludeDir).toString] #["-fPIC"] "cc"

extern_lib libvalues pkg := do
  let o ← values.o.fetch
  buildStaticLib (pkg.staticLibDir / nameToStaticLib "values") #[o]

@[default_target]
lean_lib Library where
  roots := #[`Values, `Say, `All]
  precompileModules := true

@[default_target]
lean_exe says where
  root := `Main

lean_lib Checks where
  roots := #[`CheckLibrary, `CheckInterpreted]

lean_lib ProgramChecks where
  roots := #[`CheckProgram]
  needs := #[`@/says]
