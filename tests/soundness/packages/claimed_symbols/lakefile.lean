import Lake
open Lake DSL

/-! A package whose functions are exported under names that slean's own program defines and stock Lean's
does not. The checks run them from the library (`dynlibs`), and interpreted. -/

package claimed_symbols

@[default_target]
lean_lib Claims

lean_lib Checks where
  roots := #[`CheckInterpreted]

lean_lib NativeChecks where
  roots := #[`CheckNative]
  dynlibs := #[`+Claims:dynlib]
