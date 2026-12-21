# slean-ir's own run tests

Tests in the format of Lean's `tests/compile` (a program with a `main`, its expected output in
`X.lean.out.expected`, settings in `X.lean.init.sh`), for behavior Lean's tests don't cover, run
by `tests/compile_pile.rs` with the interpreter, with `--jit` and with `--aot`. Expected outputs
are `lean --run X.lean` of Lean v4.36.0 (stdout and stderr together). A test with an
`X.lean.no_aot` file is not run with `--aot`.

- `extern_error.lean`: an interpreter error (an `extern` without implementation) raised under
  compiled code unwinds through it, and output printed before the error comes first.
- `unknown_decl.lean`: a call of a declaration that has no IR raises the interpreter's "unknown
  declaration" error when it runs, here through a closure called by native code (`List.map`).
- `cold_callee.lean`: a function compiled just in time before it ever called its callee, which
  the JIT leaves out of the batch and compiles later on its own (spec 015 FR10;
  `jit_compiles_hot_code_only` checks the JIT log).
- `hot_loop.lean`: a loop called once gets hot by its iterations, is compiled while it runs and
  finishes in native code (spec 015 FR12; `jit_compiles_hot_loops` checks the JIT log).
- `byte_array_ops.lean`: `lean.h`'s byte-array accessors, which compiled code inlines
  (`lean_byte_array_get`, `_fget`, `_uget`, `_size`): in bounds, out of bounds and at an index past
  the small numbers (spec 015 FR44).
- `int_mul_neg.lean`: small `Int` products and negations, which compiled code runs inline (spec 015
  FR27): negative results and their boxes' words, products past the small integers and big
  operands.
- `string_at_end.lean`: string positions' end tests, which compiled code runs as one comparison,
  and natural number subtractions, whose 0 it moves as an immediate (spec 015 FR66, FR67):
  positions before, at and past the end of ASCII and multi-byte strings, positions past the small
  numbers, and differences of small and big numbers that saturate at 0.
- `nat_loop_versions.lean`: a loop whose test is `i + 4 ≤ n`, whose body compiled code runs in a
  version knowing `i` small where `i + 4` is, and in the general one where it is not (spec 015
  FR46): small indices, reads past the end, a sum crossing `LEAN_MAX_SMALL_NAT` during the loop,
  and indices past it from the start.
- `nat_add_edges.lean`: `Nat` addition at the edge of the small numbers, which compiled code adds
  on their boxed forms: sums that stay small, sums just past `LEAN_MAX_SMALL_NAT` and sums with big
  numbers (spec 015 FR43).
- `array_get_default.lean`: `a[i]!` whose default is a constant computed once (a structure, 42),
  which compiled code reads in the out-of-bounds path alone: the elements in bounds, the default
  out of bounds, an empty array (spec 015 FR48; `LEAN_BACKTRACE=0` keeps the panics' messages
  alone).
- `uint_box_roundtrip.lean`: small numbers compiled code boxed from a `UInt8`, `UInt16` or
  `UInt32`, which it unboxes as the value it boxed: an index and arithmetic at each type's largest
  values, whose top bit is set (spec 015 FR49).
- `float_ops.lean`: `Float` and `Float32` arithmetic and comparisons, which compiled code runs
  inline: ordinary values, signed zeros, infinities and NaNs on either side, and a loop summing
  squares (spec 015 FR50).
- `string_ops.lean`: the strings' accessors and ASCII fast paths, which compiled code runs inline:
  lengths, characters (`Pos.Raw.get'`, `next'`, `atEnd`) and bytes of ASCII strings and of strings
  with two-, three- and four-byte characters, and equality (spec 015 FR51).
- `int_small_ops.lean`: small `Int` sums, differences and comparisons, which compiled code runs
  inline: negative results, whose box Lean's code compares as a word (`ptrAddrUnsafe` prints it),
  and results past the small integers (spec 015 FR27).

Neither runs with `--aot` here: object code raises the interpreter's error (`slean_ir_throw`),
which then unwinds through the C++ frames of the reference toolchain's `libleanshared.so`
(`lean_obj_once_cold`, initializing `main`'s closed terms), whose statically linked C++ runtime
and unwinder do not work with the process's (libgcc's). slean links one C++ runtime.
