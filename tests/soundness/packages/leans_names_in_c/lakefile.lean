import Lake
open System Lake DSL

/-! A package whose C code has functions and a constant of names that Lean's own library has: one that slean's program has
native code for (`isControl`), two that it has none for, and one that Lean's library exports a function under. In stock
Lean's process Lean's come first for whoever calls them by name. -/

package leans_names

target c.o pkg : FilePath := do
  let src ← inputTextFile <| pkg.dir / "c.c"
  buildO (pkg.buildDir / "c.o") src #["-I", (← getLeanIncludeDir).toString] #["-fPIC"] "cc"

extern_lib libc pkg := do
  buildStaticLib (pkg.staticLibDir / nameToStaticLib "c") #[← c.o.fetch]

@[default_target]
lean_lib Uses where
  precompileModules := true

/-! Without C code: slean's `lean` keeps it in memory, beside the other one. -/
@[default_target]
lean_lib Beside where
  precompileModules := true

lean_lib Checks where
  roots := #[`CheckBeside, `CheckConstant, `CheckExported, `CheckHas, `CheckLacks, `CheckOwn, `CheckRight]
