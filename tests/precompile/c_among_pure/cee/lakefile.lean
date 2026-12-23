import Lake
open Lake DSL System

package cee

lean_lib Base where
  precompileModules := true

lean_lib Cee where
  precompileModules := true

target behind.o pkg : FilePath := do
  let src ← inputTextFile <| pkg.dir / "behind.c"
  buildO (pkg.buildDir / "behind.o") src #["-I", (← getLeanIncludeDir).toString] #["-fPIC"] "cc"

target libbehind pkg : FilePath := do
  let lib := pkg.buildDir / nameToSharedLib "behind"
  (← behind.o.fetch).mapM fun o => do
    buildFileUnlessUpToDate' lib do compileSharedLib lib #[o.toString] "cc"
    return lib

lean_lib Behind where
  precompileModules := true
  needs := #[libbehind]
  moreLinkArgs := #[s!"-L{__dir__ / defaultBuildDir}", "-lbehind", s!"-Wl,-rpath,{__dir__ / defaultBuildDir}"]

target cee.o pkg : FilePath := do
  let src ← inputTextFile <| pkg.dir / "cee.c"
  buildO (pkg.buildDir / "cee.o") src #["-I", (← getLeanIncludeDir).toString] #["-fPIC"] "cc"

extern_lib libceec pkg := do
  buildStaticLib (pkg.staticLibDir / nameToStaticLib "ceec") #[← cee.o.fetch]
