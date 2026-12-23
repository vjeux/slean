import Lake
open Lake DSL

/-! Every way a name leads to a function's code (`Ways`): its own, the one it is exported under, `implemented_by`,
`csimp`, and the function passed as a value. Its names are ones that slean's own program has too. The checks
run it interpreted, from a library (`dynlibs`), from a precompiled one (`Early`, the same functions) and as a
program. -/

package ways_to_code

@[default_target]
lean_lib Ways

@[default_target]
lean_lib Early where
  precompileModules := true

@[default_target]
lean_exe ways where
  root := `Main

lean_lib Checks where
  roots := #[`CheckInterpreted, `CheckEarly]

lean_lib NativeChecks where
  roots := #[`CheckNative]
  dynlibs := #[`+Ways:dynlib]

lean_lib ProgramChecks where
  roots := #[`CheckProgram]
  needs := #[`@/ways]
