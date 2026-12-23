import Lake
open Lake DSL System

-- For `cargo xtask lake-precompile-check`: a precompiled library with C code that has a variable, which the library's
-- initializers and its functions count up and read, and that reads a file by itself. Each module's `lean` starts from
-- nothing, whoever elaborated the module before it: the first count is 1, and the file is read anew.
package counted_in_c

target cc.o pkg : FilePath := do
  let src ← inputTextFile <| pkg.dir / "cc" / "count.c"
  buildO (pkg.buildDir / "cc.o") src #["-I", (← getLeanIncludeDir).toString] #["-fPIC"] "cc"

extern_lib libcount pkg := do
  buildStaticLib (pkg.staticLibDir / nameToStaticLib "count") #[← cc.o.fetch]

lean_lib Count where
  precompileModules := true

@[default_target]
lean_lib Adv where
  globs := #[.submodules `Adv]
