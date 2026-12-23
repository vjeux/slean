import Lake
open Lake DSL

/-! `Dotted` declares constants of one component that read as Lean's of several: `«LT.lt»` is not
`LT.lt`. The checks run its functions as native code (`dynlibs`), compiled from what the module's
files say of its constants. -/

package names_with_a_dot

@[default_target]
lean_lib Dotted

lean_lib Checks where
  roots := #[`CheckLt, `CheckLe, `CheckGt, `CheckGe, `CheckRight]
  dynlibs := #[`+Dotted:dynlib]
