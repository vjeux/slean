# Fixed-layout inventory

Which constructors and fields of the types of Init, Std, Lean and Lake compiled code builds,
matches and reads (PORT-DESIGN.md §2, "Layouts"). A type whose layout any remaining compiled code
touches keeps Lean's layout (a generated view, `crates/lean-types`); a type only its own subsystem
touches can become plain Rust once that subsystem is ported.

Regenerate with `cargo xtask abi-gen --scan-layouts --mathlib <mathlib4 checkout>` ($LEAN_SYSROOT =
Lean v4.36.0's toolchain). The scan reads the mono-phase LCNF of every module in the import closure
of Init, Std, Lean, Lake and the checkout's built libraries (Mathlib and its dependencies): the
`Lean.Compiler.LCNF.monoExt` entries, whose private part keeps every compiled declaration (631,753
in 11,671 modules, in about 20 s). These are the accesses as compiled, after inlining and
specialization in each module. IR is not enough: it drops the type of a projection, while LCNF keeps
it. `summary.json` records the inputs (`source`).

## Files

- `<Module>.json`, one per module of Lean and Lake defining used types: one type per line, with per
  constructor:
  - `fields`: the field names, parameters excluded.
  - `built_by`: modules applying the constructor (every field built).
  - `matched_by`: modules matching on it (`cases` alternatives).
  - `field_reads`: per field, the modules reading it, by projection or as a field a match binds
    and uses.
  Counts are occurrences in the module's code.
- `summary.json`: per used type of Lean, Lake, Init and Std, the number of modules building,
  matching and reading it, and its fields read outside its own library (by library).

## Notes

- Types with computed fields (`Expr`, `Level`, `Name`, ...) are compiled through their
  implementation type `<T>._impl`, whose constructors (`<C>._impl`) carry the cached data first;
  their uses appear under `<T>._impl`. Their values are built through `<C>._override` functions, so
  no module builds them directly.
- Constructor applications count only constructors with a compiler layout (`ctorLayoutExt`); a type
  compiled code never touches has none.
