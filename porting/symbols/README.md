# Symbol inventory

Every C symbol of a module that another module's compiled code references (PORT-DESIGN.md §2,
"Symbols"). A module's compiled code can leave slean's binary only once each of its symbols here is
defined in Rust; the generator (`crates/lean-abi-gen`, `calls`) emits them.

Regenerate with `cargo xtask abi-gen --scan-symbols --mathlib <mathlib4 checkout>` ($LEAN_SYSROOT =
Lean v4.36.0's toolchain). The scan reads the IR of every module in the import closure of Init,
Std, Lean, Lake and the checkout's built libraries (Mathlib and its dependencies): 11,671 modules,
812,047 IR declarations, in about 15 s. `summary.json` records the inputs (`source`).

## Files

- `<Module>.json`, one per module of Lean and Lake that has referenced symbols: one symbol per line.
- `summary.json`: per defining module of Lean, Lake, Init and Std, its symbol count by form and its
  references by referencing library; totals by defining library.

## Fields of a symbol

- `symbol`: the C name (`@[export]` name, else the symbol stem with its package prefix).
- `form`: how compiled code reaches it.
  - `call`: a full application of the function's entry point. Auxiliary declarations
    (`_redArg`, specializations `_at_`/`_spec`, lambdas `_lam`, private helpers) are functions of
    their own and appear by their own names.
  - `closure`: a partial application (the closure's code); after `ExplicitBoxing` the IR names
    the boxed declaration (`X._boxed`) wherever the function has one.
  - `global`: a nullary declaration (constant or closed term): the global variable holding it.
  - `init`: the module's initializer, called by each importer's.
  - `extern`: the C function implementing an `@[extern]` declaration (the runtime's), called
    directly; no Lean module defines it, so no shim is needed.
- `boxed`: for a call, the boxed entry point (`<symbol>___boxed`) that the interpreter calls instead
  when it exists (`lookup_symbol` prefers it), so interpreted callers reference it too.
- `decl`: the declaration (the module, for `init`).
- `references`, `modules`: how many references, from how many modules.
- `by_library`: references by referencing library (first component of the module name).

References inside a module are not counted: a module's code is replaced as a whole.
