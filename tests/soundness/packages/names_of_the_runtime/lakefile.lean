import Lake
open System Lake DSL

/-! Two libraries whose C code has functions of names that Lean's runtime has, and that `lean.h` has inline. None of their own code calls these, so stock Lean's objects don't ask for them. An object that slean makes can
have other modules' code in it, which does, and it has to come to the runtime's. In `Hidden` nobody outside of the library sees the C functions, in `Shown` everybody does. (A library whose own code calls `Nat.gcd` is
no case for this: stock Lean runs the C function there, and slean the runtime's. DIFFERENCES.md, "C code with a function under the name of one of Lean's".) -/

package names_of_the_runtime

target hidden.o pkg : FilePath := do
  let src ← inputTextFile <| pkg.dir / "c.c"
  buildO (pkg.buildDir / "hidden.o") src #[] #["-fPIC", "-DHIDDEN"] "cc"

target shown.o pkg : FilePath := do
  let src ← inputTextFile <| pkg.dir / "c.c"
  buildO (pkg.buildDir / "shown.o") src #[] #["-fPIC"] "cc"

@[default_target]
lean_lib Others where
  precompileModules := true
  moreLinkArgs := #["-lm"]

@[default_target]
lean_lib Hidden where
  precompileModules := true
  moreLinkObjs := #[hidden.o]

@[default_target]
lean_lib Shown where
  precompileModules := true
  moreLinkObjs := #[shown.o]

lean_lib Checks where
  roots := #[`CheckHidden, `CheckShown]
