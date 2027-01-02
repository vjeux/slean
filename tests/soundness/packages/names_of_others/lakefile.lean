import Lake
open System Lake DSL

/-! Two libraries whose C code has functions of names that functions of other modules have: of `Others`, and of Lean's own library; or of the C library's. None of their own code calls these, so stock Lean's objects don't ask for
them. An object that slean makes can have other modules' code in it, which calls them, and it has to come to what it means. In `Hidden` nobody outside of the library sees the C functions, in `Shown` everybody does. -/

package names_of_others

target hidden.o pkg : FilePath := do
  let src ← inputTextFile <| pkg.dir / "c.c"
  buildLeanO (pkg.buildDir / "hidden.o") src #[] #["-fPIC", "-DLEAN_EXPORTING", "-DHIDDEN"]

target shown.o pkg : FilePath := do
  let src ← inputTextFile <| pkg.dir / "c.c"
  buildLeanO (pkg.buildDir / "shown.o") src #[] #["-fPIC", "-DLEAN_EXPORTING"]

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
