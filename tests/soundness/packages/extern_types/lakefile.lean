import Lake
open Lake DSL

/-! Externs that name functions of Lean's own runtime (spec 003 FR26). Where the types are not those of the
runtime's header, Lean's C compiler refuses the module, for a library that `lean` loads and for a program. Where
they are, the C function runs. -/

package extern_types

-- One library a module: a module the C compiler refuses fails all that a library's importers load. (Building the
-- library itself makes no C: these are built first, so that `lean` alone finds them.)
@[default_target]
lean_lib Width where precompileModules := true
@[default_target]
lean_lib Result where precompileModules := true
@[default_target]
lean_lib Boxed where precompileModules := true
@[default_target]
lean_lib Floats where precompileModules := true
@[default_target]
lean_lib Fits where precompileModules := true

lean_exe wide where root := `WideProgram
@[default_target]
lean_exe fits where root := `FitsProgram

lean_lib Checks where
  roots := #[`CheckWidth, `CheckResult, `CheckBoxed, `CheckFloats, `CheckFits, `CheckFitsProgram, `CheckTaggedUnchecked]
lean_lib ProgramChecks where
  roots := #[`CheckWideProgram]
  needs := #[wide]
